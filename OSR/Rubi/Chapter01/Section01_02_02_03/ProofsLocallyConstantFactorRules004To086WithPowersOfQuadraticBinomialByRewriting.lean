module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-!
# Rubi section 1.2.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions F' rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.result rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2 * (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ *
      (I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (c * (4 * x ^ 3 * 1))) (v' := ((c * (4 * x ^ 3 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5)

theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads], fun E _ => rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind) (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc'
  simp only [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_fourth_power t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.heads]) rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule086OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting]))

private theorem rule004_holds_of_conditions {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr} {cs : List Condition}
    (hC : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.result rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hc := hC env hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerEquals.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d2 := a0.1
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d3, w3⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d4 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by
    try simp only [w1]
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
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by
    try simp only [w1]
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [w1, w3, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions F' rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.result rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.integrals := rule004_holds_of_conditions L (fun _ h => h) hB

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.body rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hc'
  simp only [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.heads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.heads]) rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]))

def rule004QuadraticBase : Expr := .app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))

/-- If `2*p` is integral, only the quadratic factor still needs its cut. -/
def rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder : CalculusRule :=
  { rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting with
    id := "integration.rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) ::
      rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions
    offCutComplex := [rule004QuadraticBase] }

noncomputable def rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder_holds_complex :
    rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder.HoldsForAllExponentsWithHeads
      rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by trivial) ?_ (.inl rfl) ?_
  · intro E
    exact branchCutsAreThin_of_subset (by decide) (fun env h c hc => h c (List.mem_cons_of_mem _ hc))
      (rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting_branch_cuts_thin_complex E)
  · intro E
    let L := InterpretationLaws.complexWithHeads E
    refine rule004_holds_of_conditions L (fun _ hc => hc.2) ?_
    let r := rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder
    have hB := restrictedIntegrandHasValueAndPowers_complex E r.conditions r.body [rule004QuadraticBase] []
      [(rule004QuadraticBase, .var "p")] (by simp)
    intro env hc t ht
    obtain ⟨hF, he, hv⟩ := hB env hc t ht
    refine ⟨hF, he, fun z hz => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · have hp := hF.self_of_nhds.2
      have hi := hc.1
      slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingAtIntegralDoubledOrder] at hp hi ⊢
      have hn := L.pow.ne_zero _ _ hp
      have ht0 : t ≠ 0 := by intro h; subst t; simp at hn
      obtain ⟨j, hj⟩ := hi
      rw [hj]
      exact L.pow.int_defined _ _ ht0
    · exact hv _ (by simp [rule004QuadraticBase])

end OSR.Rubi
