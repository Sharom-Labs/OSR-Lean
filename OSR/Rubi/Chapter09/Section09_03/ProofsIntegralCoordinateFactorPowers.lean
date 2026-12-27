module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter09.Section09_03.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Factoring reciprocal and root powers across the coordinate cut -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi09_03Rule043FunctionTimesBinomialPowerRewriting with
    id := "integration.rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi09_03Rule043FunctionTimesBinomialPowerRewriting.conditions
    offCutComplex := rubi09_03Rule043FunctionTimesBinomialPowerRewriting.offCutComplex.tail }

noncomputable def rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi09_03Rule043FunctionTimesBinomialPowerRewriting.heads

private theorem rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower.conditions rubi09_03Rule043FunctionTimesBinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a")
        (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower.conditions F' rubi09_03Rule043FunctionTimesBinomialPowerRewriting.result rubi09_03Rule043FunctionTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi09_03Rule043FunctionTimesBinomialPowerRewriting.conditions := hc.2
  slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) (p)
      (P.pow ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d8 := v00.1
  have e0 : (a + (b * P.pow (x) (n))) = (b) * P.pow x (n) *
      ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) := by
    try simp only [w2, w3, w5, w6]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a + (b * P.pow (x) (n)))) (p) (P.pow ((a + (b * P.pow (x) (n)))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((b * (n * P.pow x (n + -1)))) * ((a + (b * P.pow (x) (n))))⁻¹ = (n) * x⁻¹ +
      (((a * (((-1) * n) * P.pow x (((-1) * n) + -1))) * (b)⁻¹)) *
      ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w3, w5, w6]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c101 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹)) = v0b at *
    try simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower.heads rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower.heads, rubi09_03Rule043FunctionTimesBinomialPowerRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower, rubi09_03Rule043FunctionTimesBinomialPowerRewriting])
      (fun env h c hc => h c (by simp [rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower]; tauto))
      (rubi09_03Rule043FunctionTimesBinomialPowerRewriting_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  rotate_left 2
  · exact .inl (by simp)
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hc hF ⊢
    have hbase : P.powDefined x (env "n") := by grind
    have hx0 := L.pow.ne_zero _ _ hbase
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind

theorem rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower rubi09_03Rule043FunctionTimesBinomialPowerRewriting.offCutComplex.head! integralEvenCoordinateEnv := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  ·
    filter_upwards [integral_coordinate_sample_near
      (f := fun z => 1 + z ^ 4) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])] with z ⟨hz, hs⟩
    integral_cut_point_values [rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower, rubi09_03Rule043FunctionTimesBinomialPowerRewriting] <;>
      norm_num [integralEvenCoordinateEnv, Complex.cpow_natCast, Complex.cpow_intCast, hz]
    exact ⟨.inr ⟨4, by norm_num⟩, .inl (by simpa [Complex.mem_slitPlane_iff] using hs)⟩
  all_goals
    integral_cut_point_values [rubi09_03Rule043FunctionTimesBinomialPowerRewritingIntegralXPower, rubi09_03Rule043FunctionTimesBinomialPowerRewriting] <;>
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
