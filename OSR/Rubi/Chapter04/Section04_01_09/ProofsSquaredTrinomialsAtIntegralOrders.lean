module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.IntegerNewPowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def trinomialTwiceOrder : Expr := .app2 .mul (.int 2) (.var "p")

private def squaredBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting with
    id := "integration.rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrder :: rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting.conditions }

def rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_cos (E : HeadInterpretation ℂ) :
    let r := rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.conditions
      rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.body rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.body [(squaredBase, trinomialTwiceOrder)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder, rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting, squaredBase, trinomialTwiceOrder] at hc hF ⊢
    slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, horder, hdisc, hc, -, -⟩ := hc
    rw [horder] at hF
    have hsin := hF.2.1.1
    have hsin2 := L.pow_two_mul hsin
    have hu := L.pow.ne_zero _ _ hF.2.2
    refine ⟨?_, ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩⟩
    intro hz
    apply hu
    grind
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder, rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting, squaredBase, trinomialTwiceOrder] at hc hF hz ⊢
  slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.cos ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_cos E⟩

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting with
    id := "integration.rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrder :: rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting.conditions }

def rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_tan (E : HeadInterpretation ℂ) :
    let r := rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.conditions
      rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.body rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.body [(squaredBase, trinomialTwiceOrder)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder, rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting, squaredBase, trinomialTwiceOrder] at hc hF ⊢
    slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, horder, hdisc, hc, -, -⟩ := hc
    rw [horder] at hF
    have hsin := hF.2.1.1
    have hsin2 := L.pow_two_mul hsin
    have hu := L.pow.ne_zero _ _ hF.2.2
    refine ⟨?_, ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩⟩
    intro hz
    apply hu
    grind
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder, rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting, squaredBase, trinomialTwiceOrder] at hc hF hz ⊢
  slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_tan E⟩

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting with
    id := "integration.rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrder :: rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting.conditions }

def rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_cot (E : HeadInterpretation ℂ) :
    let r := rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.conditions
      rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.body rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.body [(squaredBase, trinomialTwiceOrder)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder, rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting, squaredBase, trinomialTwiceOrder] at hc hF ⊢
    slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, horder, hdisc, hc, -, -⟩ := hc
    rw [horder] at hF
    have hsin := hF.2.1.1
    have hsin2 := L.pow_two_mul hsin
    have hu := L.pow.ne_zero _ _ hF.2.2
    refine ⟨?_, ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩⟩
    intro hz
    apply hu
    grind
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder, rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting, squaredBase, trinomialTwiceOrder] at hc hF hz ⊢
  slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_cot E⟩

private def squaredCosineBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting with
    id := "integration.rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrder :: rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting.conditions }

def rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_030 (E : HeadInterpretation ℂ) :
    let r := rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.conditions
      rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.body rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.body [(squaredCosineBase, trinomialTwiceOrder)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder, rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting, squaredCosineBase, trinomialTwiceOrder] at hc hF ⊢
    slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, horder, hdisc, hc, -, -⟩ := hc
    rw [horder] at hF
    have hCarrier := hF.2.1.1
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
  simp only [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder, rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting, squaredCosineBase, trinomialTwiceOrder] at hc hF hz ⊢
  slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_030 E⟩

/-- The residual power has integer order; the original trinomial keeps its own domain. -/
def rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting with
    id := "integration.rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder"
    offCutComplex := []
    conditions := .int trinomialTwiceOrder :: rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting.conditions }

def rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem squared_trinomial_040 (E : HeadInterpretation ℂ) :
    let r := rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.conditions
      rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.body rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.body [(squaredCosineBase, trinomialTwiceOrder)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc t hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder, rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting, squaredCosineBase, trinomialTwiceOrder] at hc hF ⊢
    slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, horder, hdisc, hc, -, -⟩ := hc
    rw [horder] at hF
    have hCarrier := hF.2.1.1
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
  simp only [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder, rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting, squaredCosineBase, trinomialTwiceOrder] at hc hF hz ⊢
  slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨-, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := hF.2.2
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

/-- The new base needs no complex cut when twice the order is an integer. -/
theorem rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => squared_trinomial_040 E⟩

end OSR.Rubi
