module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerNewPowers
import OSR.Toolkit.LocallyConstantRatios


@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The new power needs no complex branch restriction at integral order. -/
def rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder : CalculusRule :=
  { rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder"
    offCutComplex := []
    conditions := .int (.var "m") :: rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions }

def rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder.heads : List HeadSemantics := []

private theorem without_cut (E : HeadInterpretation ℂ) :
    let r := rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder.conditions
      rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body [((.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), (.var "m"))] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder] at hc
    slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, hcs⟩ := hc
    refine ⟨?_, ⟨k, (I.toInt?_eq _ _).2 hk⟩⟩
    have hu := L.pow.ne_zero _ _ hF.1.1
    exact fun hz => hu (by grind)
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder] at hc
  slope_values [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨-, q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (e * (g)⁻¹ : ℂ) ≠ 0 := by simp_all
  have kd : g ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : e ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (d + (e * x)) = (e * (g)⁻¹) * ((f + (g * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (d + (e * x)) m := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((d + (e * x))) (m) * (P.pow ((f + (g * x))) (m))⁻¹ * P.pow ((f + (g * x))) (m) =
      P.pow ((d + (e * x))) (m) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * 1)) (v' := (g * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((f + (g * x))) (m) (n) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination m * l
  · rw [g0']; linear_combination (P.pow ((f + (g * x))) (n)) * (P.pow ((a + (c * (x) ^ 2))) (p)) *
      h5
theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder_holds_complex :
    rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralFirstOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => without_cut E⟩

end OSR.Rubi
