module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsLocallyConstantFactorRules010To051OfBinomialPowerByRewriting
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Factoring reciprocal and root powers across the coordinate cut -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "n") (.var "q")) :: rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.conditions
    offCutComplex := rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.offCutComplex.tail }

noncomputable def rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.heads

private theorem rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower.conditions rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))
        (.pow (.var "e") (.int (-1))))), (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower.conditions F' rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.conditions := hc.2
  slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "mn" = mn, env "n"
      = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4, q5⟩ := hc
  subst hj1
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : ((-1) * n) = mn := q2.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d2 := a0.1
  obtain ⟨d3, w3⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a1.zpow L (-1)).congr (b := (((-1) * n) * q)) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q)
      (P.pow ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d8, w8⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d9 := v00.1
  have e0 : (d + (e * P.pow (x) (((-1) * n)))) = (e) * P.pow x (((-1) * n)) *
      ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) := by
    try simp only [w1, w3, w4, w5, w6, w7]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * q)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d + (e * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((d + (e * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d10 := u00.1
  obtain ⟨d11, w11⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((e * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((d + (e * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ +
      (((d * (n * P.pow x (n + -1))) * (e)⁻¹)) * ((1 + ((d * P.pow (x) (n)) * (e)⁻¹)))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w1, w3, w4, w5, w6, w7]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c111 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d + (e * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w11 ⊢
    generalize (1 + ((d * P.pow (x) (n)) * (e)⁻¹)) = v0b at *
    try simp only [w1, w3, w4, w5, w6, w7, w8, w11, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, w3, w4, w5, w6, w7, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower.heads rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower.heads, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting])
      (fun env h c hc => h c (by simp [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower]; tauto))
      (rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  rotate_left 2
  · exact .inl (by simp)
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting] at hc hF ⊢
    have hbase : P.powDefined x (env "n") := by grind
    have hx0 := L.pow.ne_zero _ _ hbase
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind


/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.conditions
    offCutComplex := rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex.tail }

noncomputable def rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.heads

private theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower.conditions rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "p"))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower.conditions F' rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.conditions := hc.2
  slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * P.pow (x) (n)))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * P.pow (x) (n)))) (p) (P.pow ((b + (c * P.pow (x) (n)))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d8 := v00.1
  have e0 : ((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n)))) = P.pow x (n) *
      ((b + (c * P.pow (x) (n)))) := by
    try simp only [w2, w3, w5, w6]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n))))) (p)
      (P.pow (((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n))))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * (n * P.pow x (n + -1))) + (c * ((2 * n) * P.pow x ((2 * n) + -1))))) *
      (((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n)))))⁻¹ = (n) * x⁻¹ +
      ((c * (n * P.pow x (n + -1)))) * ((b + (c * P.pow (x) (n))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by
    try simp only [w2, w3, w5, w6]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (b + (c * P.pow (x) (n))) = v0b at *
    try simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads, rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting])
      (fun env h c hc => h c (by simp [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower]; tauto))
      (rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  rotate_left 2
  · exact .inl (by simp)
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] at hc hF ⊢
    have hbase : P.powDefined x (env "n") := by grind
    have hx0 := L.pow.ne_zero _ _ hbase
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind

theorem rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.offCutComplex.head! integralEvenCoordinateEnv := by
  have hneg : (-1 : ℂ) ^ (-4 : ℤ) = 1 := by
    rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, zpow_neg]
    norm_num
  have hnegC : (-1 : ℂ) ^ (-4 : ℂ) = 1 := by
    rw [show (-4 : ℂ) = ((-4 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, hneg]
  apply integral_retained_cut_point rfl (by analytic_power_expression) (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingIntegralXPower, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting] <;>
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

theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex.head! integralEvenCoordinateEnv := by
  have hneg : (-1 : ℂ) ^ (-4 : ℤ) = 1 := by
    rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, zpow_neg]
    norm_num
  have hnegC : (-1 : ℂ) ^ (-4 : ℂ) = 1 := by
    rw [show (-4 : ℂ) = ((-4 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, hneg]
  apply integral_retained_cut_point rfl (by analytic_power_expression) (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] <;>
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
