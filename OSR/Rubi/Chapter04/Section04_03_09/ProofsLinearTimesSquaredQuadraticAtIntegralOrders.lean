module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerNewPowers
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def twiceQuadraticOrder03 : Expr := .app2 .mul (.int 2) (.var "n")

private def tanBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))

/-- The new square base needs no cut when twice the order is an integer. -/
def rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting with
    id := "integration.rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder"
    conditions := .int twiceQuadraticOrder03 :: rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.conditions
    offCutComplex := [] }

def rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem tan_quadratic (E : HeadInterpretation ℂ) :
    let r := rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder.conditions
      rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.body rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting.body [(tanBase, twiceQuadraticOrder03)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder, tanBase, twiceQuadraticOrder03] at hc ⊢
    slope_values [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting] at hc hF ⊢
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
  simp only [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder, twiceQuadraticOrder03] at hc
  simp only [tanBase, twiceQuadraticOrder03] at hz
  slope_values [rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨-, q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.tan L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2)) n := hF.2.2
  have e0 : (4 * c) * ((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.tan ((d + (e * x)))))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.tan ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.tan ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))) +
      (c * (2 * I.tan ((d + (e * x))) ^ 1 * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))))
      (w' := ((2 * c) * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.tan ((d + (e * x)))))) * h5


theorem rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => tan_quadratic E⟩

private def cotBase : Expr := .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
  (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))

/-- The new square base needs no cut when twice the order is an integer. -/
def rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting with
    id := "integration.rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder"
    conditions := .int twiceQuadraticOrder03 :: rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.conditions
    offCutComplex := [] }

def rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem cot_quadratic (E : HeadInterpretation ℂ) :
    let r := rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder.conditions
      rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.body rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting.body [(cotBase, twiceQuadraticOrder03)] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder, cotBase, twiceQuadraticOrder03] at hc ⊢
    slope_values [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting] at hc hF ⊢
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
  simp only [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder, twiceQuadraticOrder03] at hc
  simp only [cotBase, twiceQuadraticOrder03] at hz
  slope_values [rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨-, q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.cot L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .cot ((d + (e * x))))) +
      (c * (I.fn .cot ((d + (e * x)))) ^ 2)) n := hF.2.2
  have e0 : (4 * c) * ((a + (b * I.fn .cot ((d + (e * x))))) +
      (c * (I.fn .cot ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .cot ((d + (e * x))))) + (c * (I.fn .cot ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .cot ((d + (e * x))))) + (c * (I.fn .cot ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))) +
      (c * (2 * I.fn .cot ((d + (e * x))) ^ 1 * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .cot ((d + (e * x)))))) * h5


theorem rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder_holds_complex :
    rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => cot_quadratic E⟩

end OSR.Rubi
