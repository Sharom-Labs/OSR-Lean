module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRules105To109OfXPowerAndTwoBinomialPowersByRewriting
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Factoring reciprocal and root powers across the coordinate cut -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "mn") (.var "q")) :: rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.offCutComplex.tail }

noncomputable def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.heads

private theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower.conditions rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "mn")),
        ((.var "x"), (.app2 .mul (.var "mn") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d")
        (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1))))),
        (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower.conditions F' rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.conditions := hc.2
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn" = mn, env
      "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4⟩ := hc
  subst hj1
  obtain rfl : ((-2) * mn) = n2 := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (mn) (P.pow x (mn)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((mn * q)) (P.pow x ((mn * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a1.zpow L (-2)).congr (b := ((-2) * mn)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := ((a1.zpow L j1).add L (a2.zpow L (-1))).congr
      (b := (((-1) * mn) * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a1.zpow L (-1)).congr (b := ((-1) * mn)) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := (a0.add L a2).congr (b := (m + (mn * q))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (mn + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * mn) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q)
      (P.pow ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : (d + (e * P.pow (x) (mn))) = (e) * P.pow x (mn) *
      ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) := by
    try simp only [w3, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (mn) = y1 at *
    all_goals try generalize P.pow x ((mn * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d + (e * P.pow (x) (mn)))) (q) (P.pow ((d + (e * P.pow (x) (mn)))) (q))
      := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((e * (mn * P.pow x (mn + -1)))) * ((d + (e * P.pow (x) (mn))))⁻¹ = (mn) * x⁻¹ +
      (((d * (((-1) * mn) * P.pow x (((-1) * mn) + -1))) * (e)⁻¹)) *
      ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7, w8]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (mn) = y1 at *
    try generalize P.pow x ((mn * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c121 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d + (e * P.pow (x) (mn))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize (1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹)) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (mn) = y1 at *
    try generalize P.pow x ((mn * q)) = y2 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting])
      (fun env h c hc => h c (by simp [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower]; tauto))
      (rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  rotate_left 3
  · exact .inl (by simp)
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hc hF ⊢
    have hbase : P.powDefined x (env "m") := by grind
    have hx0 := L.pow.ne_zero _ _ hbase
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.offCutComplex.head! integralEvenCoordinateEnv := by
  have hneg : (-1 : ℂ) ^ (-4 : ℤ) = 1 := by
    rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, zpow_neg]
    norm_num
  have hnegC : (-1 : ℂ) ^ (-4 : ℂ) = 1 := by
    rw [show (-4 : ℂ) = ((-4 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, hneg]
  apply integral_retained_cut_point rfl (by analytic_power_expression) (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIntegralXPower, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] <;>
      norm_num [integralEvenCoordinateEnv, intValue?_eq_some_iff, Complex.cpow_natCast, Complex.cpow_intCast, hneg, hnegC]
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
