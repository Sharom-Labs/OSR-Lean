module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerNewPowers
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def linear : Expr := .app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))

/-- An integral order removes the cut of the extracted monomial factor. -/
def rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders : CalculusRule :=
  { rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders"
    offCutComplex := []
    conditions := .int (.var "m") :: .int (.var "p") :: rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions }

def rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders.heads : List HeadSemantics := []

private theorem result_near (E : HeadInterpretation ℂ) :
    let r := rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  intro r
  let parent := rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P r.conditions parent.body parent.body
      [(.var "x", .var "m"), (.var "x", .var "p"), (linear, .var "p")] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    have hf := hN.self_of_nhds
    simp only [r, rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders] at hc
    simp only [parent] at *; slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc hf
    obtain ⟨⟨m, hm⟩, ⟨p, hp⟩, -⟩ := hc
    have hx := right_ne_zero_of_mul (L.pow.ne_zero _ _ hf.1.1)
    have hq := L.pow.ne_zero _ _ hf.2
    have hl : env "b" + env "c" * x ≠ 0 := by
      intro h
      apply hq
      linear_combination x * h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    all_goals simp only [linear]
    all_goals slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting]
    · exact ⟨hx, m, (I.toInt?_eq _ _).2 hm⟩
    · exact ⟨hx, p, (I.toInt?_eq _ _).2 hp⟩
    · exact ⟨hl, p, (I.toInt?_eq _ _).2 hp⟩
  dsimp only [linear, parent, r] at hB
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) rfl
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by ring
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by ring
  have u10 : PowerEquals P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0 (by
    ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    simp only [w1]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (m) = yv1 at *
    generalize P.pow u1b (p) = yv2 at *
    field_simp

theorem rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders_holds_complex :
    rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule084XPowerTimesLinearPowerTimesQuadraticPowerRewritingAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => result_near E⟩

end OSR.Rubi
