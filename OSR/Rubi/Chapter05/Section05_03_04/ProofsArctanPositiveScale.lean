module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-!
# The arctangent rewrite at any real quadratic order

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A positive scale permits every order in the real power law. -/
def rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder : CalculusRule := { rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting with
  id := "integration.rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:36"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "d") (.int 0)] }

def rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.heads : List HeadSemantics := []

private theorem rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder_holds_with_heads (E : HeadInterpretation ℝ) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.conditions rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))),
        (.var "q"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.conditions F' rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.result rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.integrals := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder, rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting] at hc hF hz ⊢
  slope_values [rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder] at hc hF hz ⊢
  have hd : 0 < env "d" := by
    exact hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2⟩ := hc
  obtain rfl : ((c) ^ 2 * d) = e := q1.symm
  have hz0 := hz
  have k0 : (d : ℝ) ≠ 0 := hd.ne'
  have e0 : (d + (((c) ^ 2 * d) * (x) ^ 2)) = (d) * ((1 + ((c) ^ 2 * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (((c) ^ 2 * d) * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have hv : 0 < 1 + c ^ 2 * x ^ 2 := by positivity
  have hu : 0 < d + c ^ 2 * d * x ^ 2 := e0 ▸ mul_pos hd hv
  have ru : I.rootDefined (d + c ^ 2 * d * x ^ 2) 2 := (real_root_defined_two _).2 hu.le
  have rv : I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := (real_root_defined_two _).2 hv.le
  have ru0 := L.root_ne_zero ru hu.ne'
  have rv0 := L.root_ne_zero rv hv.ne'
  have d1 : P.powDefined d (q + 1 * (2 : ℝ)⁻¹) := .inl hd
  have h5 : P.pow d (q + 1 * (2 : ℝ)⁻¹) * I.root (1 + c ^ 2 * x ^ 2) 2 *
      (I.root (d + c ^ 2 * d * x ^ 2) 2)⁻¹ * P.pow (1 + c ^ 2 * x ^ 2) q =
        P.pow (d + c ^ 2 * d * x ^ 2) q := by
    rw [← L.pow_half _ hu.ne', ← L.pow_half _ hv.ne']
    change d ^ (q + 1 * (2 : ℝ)⁻¹) * (1 + c ^ 2*x^2) ^ (2 : ℝ)⁻¹ *
      ((d + c ^ 2*d*x^2) ^ (2 : ℝ)⁻¹)⁻¹ * (1+c^2*x^2)^q = (d+c^2*d*x^2)^q
    rw [e0, Real.mul_rpow hd.le hv.le, Real.mul_rpow hd.le hv.le, one_mul, Real.rpow_add hd]
    field_simp [(Real.rpow_pos_of_pos hd _).ne', (Real.rpow_pos_of_pos hv _).ne']
  have l := logarithmic_derivative_eq_of_proportional (u' := (((c) ^ 2 * d) * (2 * x ^ 1 * 1)))
      (v' := ((c) ^ 2 * (2 * x ^ 1 * 1))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow ((a + (b * I.arctan ((c * x))))) (p)) * h5

theorem rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.heads rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder.heads], fun E _ => rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder_holds_with_heads E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder, rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting] at hc hx ⊢
  slope_values [rubi05_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAtAnyRealOrder] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "q" : ℝ) = j) ∨ 0 < env "d" := .inr hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2⟩ := hc
  obtain rfl : ((c) ^ 2 * d) = e := q1.symm
  have e0 : (d + (((c) ^ 2 * d) * (x) ^ 2)) = (d) * ((1 + ((c) ^ 2 * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0


end OSR.Rubi
