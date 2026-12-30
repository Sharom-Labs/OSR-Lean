module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def quarticExtractionQuadratic : Expr := .app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
private def scaled : Expr := .app2 .mul (.var "d") (.var "x")
def quarticExtractionDoubleOrder : Expr := .app2 .mul (.int 2) (.var "p")

/-- An integral order removes the cut of the extracted monomial factor. -/
def rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder : CalculusRule :=
  { rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting with
    id := "integration.rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder"
    offCutComplex := [quarticExtractionQuadratic]
    conditions := .int quarticExtractionDoubleOrder :: rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.conditions }

def rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder.heads : List HeadSemantics := []

private theorem result_near (E : HeadInterpretation ℂ) :
    let r := rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions (undefinedOnBranchCutsOf r.body r.offCutComplex) r.result r.integrals := by
  intro r
  let parent := rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P r.conditions parent.body
      (undefinedOnBranchCutsOf parent.body [quarticExtractionQuadratic])
      [(quarticExtractionQuadratic, .var "p"), (scaled, quarticExtractionDoubleOrder)] := by
    have h0 := restrictedIntegrandHasValueAndPowers_complex E r.conditions parent.body [quarticExtractionQuadratic] []
      [(quarticExtractionQuadratic, .var "p")] (by simp)
    intro env hc x hN
    obtain ⟨hf, hv, hq⟩ := h0 env hc x hN
    refine ⟨hf, hv, fun z hz => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hq _ (List.mem_singleton.2 rfl)
    · have hF := hf.self_of_nhds
      simp only [r, rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder, quarticExtractionDoubleOrder] at hc
      simp only [scaled, quarticExtractionDoubleOrder]
      simp only [parent] at *; slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at hc hF ⊢
      obtain ⟨⟨k, hk⟩, -⟩ := hc
      exact L.pow.defined_of_toInt?_of_ne_zero (L.pow.ne_zero _ _ hF.1) ⟨k, (I.toInt?_eq _ _).2 hk⟩
  dsimp only [quarticExtractionQuadratic, scaled, quarticExtractionDoubleOrder, parent, r] at hB
  dsimp only [r]
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by ring
  have u00 : PowerEquals P (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)
      (P.pow (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d2 := u00.1
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by ring)
  have e1 : (d * x) = (d) * x := by ring
  have u10 : PowerEquals P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerEquals P ((d * x)) ((2 * p)) (P.pow ((d * x)) ((2 * p))) := ⟨by grind, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  have d4 := u11.1
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * p))) rfl
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 nu11 u1n w5 ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    simp only [w5]
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    generalize P.pow u1b (m) = yv2 at *
    generalize P.pow u1b ((2 * p)) = yv3 at *
    field_simp

theorem rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder_holds_complex :
    rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by trivial)
      (by
        intro E
        refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
        obtain rfl : e = quarticExtractionQuadratic := List.mem_singleton.1 he
        simp only [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewritingAtIntegralDoubleOrder] at hc
        slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at hc
        refine ⟨.of_forall (fun v => ?_), ?_⟩
        · slope_values [quarticExtractionQuadratic]
        · exact (((HasNonzeroDerivativeNear.sq t).const_mul (c := env "c") hc.2).const_add (env "b")).congr
            fun v => by slope_values [quarticExtractionQuadratic])
      (.inl rfl) result_near

end OSR.Rubi
