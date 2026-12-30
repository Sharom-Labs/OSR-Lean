module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerNewPowers
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def twiceQuadraticOrder05 : Expr := .app2 .mul (.int 2) (.var "n")

private def secBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))

/-- The new square base needs no cut when twice the order is an integer. -/
def rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting with
    id := "integration.rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder"
    conditions := .int twiceQuadraticOrder05 :: rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.conditions
    offCutComplex := [] }

def rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem sec_quadratic (E : HeadInterpretation ℂ) :
    let r := rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder.conditions
      rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.body rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting.body [(secBase, twiceQuadraticOrder05)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder, secBase, twiceQuadraticOrder05] at hc ⊢
    slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, hdisc, hc0, -⟩ := hc
    have hu := L.pow.ne_zero _ _ hF.2.2
    refine ⟨?_, ⟨k, (I.toInt?_eq _ _).2 hk⟩⟩
    intro hz
    apply hu
    grind
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder, twiceQuadraticOrder05] at hc
  simp only [secBase, twiceQuadraticOrder05] at hz
  slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨-, q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.sec L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .sec ((d + (e * x))))) +
      (c * (I.fn .sec ((d + (e * x)))) ^ 2)) n := hF.2.2
  have e0 : (4 * c) * ((a + (b * I.fn .sec ((d + (e * x))))) +
      (c * (I.fn .sec ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .sec ((d + (e * x))))) + (c * (I.fn .sec ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .sec ((d + (e * x))))) + (c * (I.fn .sec ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))) +
      (c * (2 * I.fn .sec ((d + (e * x))) ^ 1 * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) *
      (e * 1)))))) (w' := ((2 * c) * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))
      u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .sec ((d + (e * x)))))) * h5


theorem rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => sec_quadratic E⟩

private def cscBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))

/-- The new square base needs no cut when twice the order is an integer. -/
def rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting with
    id := "integration.rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder"
    conditions := .int twiceQuadraticOrder05 :: rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.conditions
    offCutComplex := [] }

def rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem csc_quadratic (E : HeadInterpretation ℂ) :
    let r := rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder.conditions
      rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.body rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting.body [(cscBase, twiceQuadraticOrder05)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder, cscBase, twiceQuadraticOrder05] at hc ⊢
    slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, hdisc, hc0, -⟩ := hc
    have hu := L.pow.ne_zero _ _ hF.2.2
    refine ⟨?_, ⟨k, (I.toInt?_eq _ _).2 hk⟩⟩
    intro hz
    apply hu
    grind
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder, twiceQuadraticOrder05] at hc
  simp only [cscBase, twiceQuadraticOrder05] at hz
  slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨-, q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.csc L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .csc ((d + (e * x))))) +
      (c * (I.fn .csc ((d + (e * x)))) ^ 2)) n := hF.2.2
  have e0 : (4 * c) * ((a + (b * I.fn .csc ((d + (e * x))))) +
      (c * (I.fn .csc ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .csc ((d + (e * x))))) + (c * (I.fn .csc ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .csc ((d + (e * x))))) + (c * (I.fn .csc ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) *
      (e * 1))) + (c * (2 * I.fn .csc ((d + (e * x))) ^ 1 *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) u0 w0
      e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .csc ((d + (e * x)))))) * h5


theorem rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => csc_quadratic E⟩

end OSR.Rubi
