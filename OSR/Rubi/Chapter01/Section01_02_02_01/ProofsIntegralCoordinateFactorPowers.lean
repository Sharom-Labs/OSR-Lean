module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Factoring reciprocal and root powers across the coordinate cut -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_02_01Rule027QuarticPowerRewriting with
    id := "integration.rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_02_01Rule027QuarticPowerRewriting.conditions
    offCutComplex := rubi01_02_02_01Rule027QuarticPowerRewriting.offCutComplex.tail }

noncomputable def rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_02_01Rule027QuarticPowerRewriting.heads

private theorem rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower.conditions rubi01_02_02_01Rule027QuarticPowerRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower.conditions F' rubi01_02_02_01Rule027QuarticPowerRewriting.result rubi01_02_02_01Rule027QuarticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi01_02_02_01Rule027QuarticPowerRewriting.conditions := hc.2
  slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  have q1 := hc
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)
      (P.pow (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower.heads rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower.heads, rubi01_02_02_01Rule027QuarticPowerRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower, rubi01_02_02_01Rule027QuarticPowerRewriting])
      (fun env h c hc => h c (by simp [rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower]; tauto))
      (rubi01_02_02_01Rule027QuarticPowerRewriting_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  rotate_left 1
  · exact .inl (by simp)
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi01_02_02_01Rule027QuarticPowerRewriting] at hc hF ⊢
    have hx0 : x ≠ 0 := by
      intro h
      exact (L.pow.ne_zero _ _ hF) (by simp [h])
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind

theorem rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower rubi01_02_02_01Rule027QuarticPowerRewriting.offCutComplex.head! integralEvenCoordinateEnv := by
  apply integral_retained_cut_point rfl (by analytic_power_expression) (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_02_02_01Rule027QuarticPowerRewritingIntegralXPower, rubi01_02_02_01Rule027QuarticPowerRewriting] <;>
      norm_num [integralEvenCoordinateEnv, intValue?_eq_some_iff, Complex.cpow_natCast, Complex.cpow_intCast, zpow_neg]
  all_goals
    repeat' apply And.intro
  all_goals
    first
    | (exact Or.inr ⟨1, by norm_num⟩; done)
    | (exact Or.inr ⟨2, by norm_num⟩; done)
    | (refine ⟨1, ?_⟩; norm_num; done)
    | (refine ⟨2, ?_⟩; norm_num; done)
    | (refine ⟨4, ?_⟩; norm_num; done)
    | (refine ⟨6, ?_⟩; norm_num; done)
    | (refine ⟨8, ?_⟩; norm_num; done)
    | (refine ⟨-4, ?_⟩; norm_num; done)
    | (refine ⟨-8, ?_⟩; norm_num; done)

end OSR.Rubi
