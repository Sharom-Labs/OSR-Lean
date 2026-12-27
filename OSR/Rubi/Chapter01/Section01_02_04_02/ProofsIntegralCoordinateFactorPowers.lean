module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Heads.EllipticF
import OSR.Rubi.Chapter01.Section01_02_04_02.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Factoring reciprocal and root powers across the coordinate cut -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))) :: rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.conditions
    offCutComplex := rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.offCutComplex.tail }

noncomputable def rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.heads

private theorem rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower.conditions rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))),
        ((.var "x"), (.var "n")), ((.app2 .add (.app2 .add (.var "a")
        (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n")
        (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c")
        (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n")
        (.app2 .mul (.int (-1)) (.var "q"))))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower.conditions F' rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.result rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.conditions := hc.2
  slope_values [rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" =
      r at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : ((2 * n) + ((-1) * q)) = r := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((q * (2)⁻¹)) (P.pow x ((q * (2)⁻¹))) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.zpow L (2)).congr (b := q) (by push_cast; ring)
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := ((a1.zpow L (-2)).add L (a2.zpow L (2))).congr (b := ((2 * n) + ((-1) * q)))
      (by push_cast; ring)
  have d5 := a1.1
  obtain ⟨d6, w6⟩ := (a2.add L (a1.zpow L (-2))).congr (b := (n + ((-1) * q))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((a1.zpow L (-4)).add L (a2.zpow L (2))).congr (b := (2 * (n + ((-1) * q))))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (a0.add L (a1.zpow L (-1))).congr (b := (m + (((-1) * q) * (2)⁻¹)))
      (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (2))).congr (b := (q + (-1)))
      (by push_cast; ring)
  obtain ⟨d10, w10⟩ := ((PowerEquals.int L x0 (-1)).add L a2).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-2))).add L
      (a2.zpow L (2))).congr (b := (((2 * n) + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d12, w12⟩ := (((PowerEquals.int L x0 (-1)).add L a2).add L (a1.zpow L (-2))).congr
      (b := ((n + ((-1) * q)) + (-1))) (by push_cast; ring)
  obtain ⟨d13, w13⟩ := (((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-4))).add L
      (a2.zpow L (2))).congr (b := ((2 * (n + ((-1) * q))) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) ((2)⁻¹)
      (I.root (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) 2) := ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q)))))
      = P.pow x (q) * (((a + (b * P.pow (x) ((n + ((-1) * q))))) +
      (c * P.pow (x) ((2 * (n + ((-1) * q))))))) := by
    simp only [w2, w4, w6, w7, w8, w9, w10, w11, w12, w13]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x ((q * (2)⁻¹)) = y1 at *
    all_goals try generalize P.pow x (n) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2 := by grind
  have u0n : (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) ((2)⁻¹)
      (I.root ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q)))))) 2) := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((((a * (q * P.pow x (q + -1))) + (b * (n * P.pow x (n + -1)))) +
      (c * (((2 * n) + ((-1) * q)) * P.pow x (((2 * n) + ((-1) * q)) + -1))))) *
      ((((a * P.pow (x) (q)) + (b * P.pow (x) (n))) + (c * P.pow (x) (((2 * n) + ((-1) * q))))))⁻¹ =
      (q) * x⁻¹ + (((b * ((n + ((-1) * q)) * P.pow x ((n + ((-1) * q)) + -1))) +
      (c * ((2 * (n + ((-1) * q))) * P.pow x ((2 * (n + ((-1) * q))) + -1))))) *
      (((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q)))))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w2, w4, w6, w7, w8, w9, w10, w11, w12, w13]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x ((q * (2)⁻¹)) = y1 at *
    generalize P.pow x (n) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (((a * P.pow (x) (q)) + (b * P.pow (x) (n))) +
      (c * P.pow (x) (((2 * n) + ((-1) * q))))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((a + (b * P.pow (x) ((n + ((-1) * q))))) + (c * P.pow (x) ((2 * (n + ((-1) * q))))))
      = v0b at *
    simp only [w2, w4, w6, w7, w8, w9, w10, w11, w12, w13, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x ((q * (2)⁻¹)) = y1 at *
    generalize P.pow x (n) = y2 at *
    generalize I.root v0b 2 = yv0 at *
    generalize I.root u0b 2 = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower.heads rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower.heads, rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower, rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting])
      (fun env h c hc => h c (by simp [rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower]; tauto))
      (rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  rotate_left 3
  · exact .inl (by simp)
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting] at hc hF ⊢
    have hbase : P.powDefined x (env "m") := by grind
    have hx0 := L.pow.ne_zero _ _ hbase
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind

theorem rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.offCutComplex.head! integralEvenCoordinateEnv := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  ·
    filter_upwards [integral_coordinate_sample_near
      (f := fun z => z ^ 2 + z ^ 4 + z ^ 6) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])] with z ⟨hz, hs⟩
    integral_cut_point_values [rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower, rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting] <;>
      norm_num [integralEvenCoordinateEnv, Complex.cpow_natCast, Complex.cpow_intCast, hz]
    have hpoly : (((0 < z.re ∨ ¬z.im = 0) ∨ ∃ k : ℤ, (2 : ℂ) = k) ∧
        ((0 < z.re ∨ ¬z.im = 0) ∨ ∃ k : ℤ, (4 : ℂ) = k)) ∧
        ((0 < z.re ∨ ¬z.im = 0) ∨ ∃ k : ℤ, (6 : ℂ) = k) :=
      ⟨⟨.inr ⟨2, by norm_num⟩, .inr ⟨4, by norm_num⟩⟩, .inr ⟨6, by norm_num⟩⟩
    have hroot := And.intro hpoly (And.intro
      (show intValue? (2 : ℂ) = some 2 by norm_num [intValue?_eq_some_iff])
      (Or.inl (by simpa [Complex.mem_slitPlane_iff] using hs) :
        (0 < (z ^ 2).re + (z ^ 4).re + (z ^ 6).re ∨ ¬(z ^ 2).im + (z ^ 4).im + (z ^ 6).im = 0) ∨
          z ^ 2 + z ^ 4 + z ^ 6 = 0))
    exact ⟨.inr ⟨1, by norm_num⟩, hroot, .inl (OSR.Heads.sqrt_ne_zero_of_mem_slitPlane hs)⟩
  all_goals
    integral_cut_point_values [rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingIntegralXPower, rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting] <;>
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
