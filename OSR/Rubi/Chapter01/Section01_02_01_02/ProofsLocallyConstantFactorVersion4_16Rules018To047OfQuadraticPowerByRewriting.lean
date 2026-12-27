module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.result
      rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by
    obtain ⟨_, _, ⟨n, h⟩, hr⟩ := hc
    exact ⟨n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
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
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * x))) (m)) * h5

theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "p" = p at *
  have q1 := hc
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0 (by
    try simp only [w1]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    simp only [w1, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (m) = yv1 at *
    generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hv ⊢,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewriting]))

end OSR.Rubi
