module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_04_01.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Factoring coordinate powers across the cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_04_01Rule008PowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "p") (.var "q")) :: rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.conditions
    offCutComplex := rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.offCutComplex.tail }

noncomputable def rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.heads

private theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower.conditions rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "q")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "p") (.var "q"))),
        ((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2)
        (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower.conditions F' rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.result rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.conditions := hc.2
  slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "r" =
      r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerEquals P x (q) (P.pow x (q)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((p * q)) (P.pow x ((p * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := ((a0.zpow L (-1)).add L (a1.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d4 := a2.1
  obtain ⟨d5, w5⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((a0.zpow L (-2)).add L (a1.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).add L
      (a1.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d10, w10⟩ := (((PowerEquals.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).add L
      (a1.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p) (P.pow
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))) (p))
      := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d12 := v00.1
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w3, w5, w6, w7, w8, w9, w10, w11]
    all_goals try generalize P.pow x (q) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((p * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) (p) (P.pow
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))
      (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d13 := u00.1
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w3, w5, w6, w7, w8, w9, w10, w11]
    generalize P.pow x (q) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((p * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    try simp only [w3, w5, w6, w7, w8, w9, w10, w11, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (q) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((p * q)) = y2 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower.heads rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower.heads, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting])
      (fun env h c hc => h c (by simp [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower]; tauto))
      (rubi01_02_04_01Rule008PowerOfXPowerSumRewriting_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  rotate_left 3
  · exact .inl (by simp)
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] at hc hF ⊢
    have hbase : P.powDefined x (env "q") := by grind
    have hx0 := L.pow.ne_zero _ _ hbase
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind

theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower rubi01_02_04_01Rule008PowerOfXPowerSumRewriting.offCutComplex.head! := by
  apply integral_retained_cut_point rfl (by analytic_power_expression) (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingIntegralXPower, rubi01_02_04_01Rule008PowerOfXPowerSumRewriting] <;>
      norm_num [integralCoordinateEnv, intValue?_eq_some_iff, Complex.cpow_natCast, Complex.cpow_intCast]
  all_goals
    repeat' apply And.intro
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩

end OSR.Rubi
