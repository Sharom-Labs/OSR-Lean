module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRule017AndVersion4_16Rule006
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.2.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.result
      rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by
    obtain ⟨_, ⟨n, h⟩, hr⟩ := hc
    exact ⟨2 * n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1))))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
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
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (a) * ((1 + (((2 * c) * (x) ^ 2) * (b)⁻¹))) ^ 2
      := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_scaled_pow_div_square_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logDeriv_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (((2 * c) * (2 * x ^ 1 * 1)) * (b)⁻¹)) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d * x)) (m)) * h5

theorem rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (2 * (env "c")) * ((env "b"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting]
      ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.conditions rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .mul (.var "d") (.var "x")), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.conditions F' rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.result rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  have q1 := hc
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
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
      (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (d * x) = (d) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((d * x)) (m) (P.pow ((d * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerEquals P ((d * x)) ((2 * p)) (P.pow ((d * x)) ((2 * p))) := ⟨by grind, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  have d4 := u11.1
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * p))) (by push_cast; ring)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (d * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 nu11 u1n w5 ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [w5, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    try generalize P.pow u1b (m) = yv2 at *
    try generalize P.pow u1b ((2 * p)) = yv3 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.conditions rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.body rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at hc'
  simp only [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d")) (by
      have h := hF.self_of_nhds
      slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting] at h
      exact left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _
        (show (PowerExtension.complexWithHeads E).powDefined ((env "d") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.heads rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting.heads]) rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting]))

theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b")
        (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int 2))) (.int (-1))))), (.var "p")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2)))
        (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1))
        (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int 2)))) (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  have qd := L.termIsDefined_of_defined hc.2.1
  slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at qd
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have s2 := L.root_sq _ qd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  obtain ⟨hU, hV⟩ := hz
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by grind
  have pr : (b + s) * (b + -1 * s) = 4 * a * c := by linear_combination -s2
  have a0 : a ≠ 0 := by grind
  have h0 : c ≠ 0 := by grind
  have pn : (b + s) * (b + -1 * s) ≠ 0 := pr ▸ mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
  have b1 := left_ne_zero_of_mul pn
  have b2 := right_ne_zero_of_mul pn
  have h1 := mul_inv_cancel₀ b1
  have h2 := mul_inv_cancel₀ b2
  have p1 : 4 * a * c * ((b + s)⁻¹ * (b + -1 * s)⁻¹) = 1 := by
    linear_combination (b + s) * (b + s)⁻¹ * h2 + h1 - (b + s)⁻¹ * (b + -1 * s)⁻¹ * pr
  have p2 : 2 * a * c * ((b + s)⁻¹ + (b + -1 * s)⁻¹) = b := by
    linear_combination -2 * a * c * (b + s)⁻¹ * h2 - 2 * a * c * (b + -1 * s)⁻¹ * h1 + b * p1
  have ev : a + b * x ^ 2 + c * x ^ 4 = a * (1 + 2 * c * x ^ 2 * (b + s)⁻¹) *
      (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) := by
    linear_combination -x ^ 2 * p2 - c * x ^ 2 ^ 2 * p1
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have m4 := L.pow.int_defined a j (by grind)
  have ej : (a + b * x ^ 2 + c * x ^ 4) ^ j = a ^ j * (1 + 2 * c * x ^ 2 * (b + s)⁻¹) ^ j *
      (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) ^ j := by
    rw [ev, mul_zpow, mul_zpow]
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b * (2 * x ^ 1) + c * (4 * x ^ 3))
      (v' := 2 * c * (2 * x ^ 1) * (b + s)⁻¹)
      (w' := 2 * c * (2 * x ^ 1) * (b + -1 * s)⁻¹) t0 u0 v0 ev (by
        linear_combination -(2 * x ^ 1) * p2 - 2 * c * x ^ 2 * (2 * x ^ 1) * p1)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    have n5 := zpow_ne_zero j a0
    rw [g1, g2, g3, L.pow.pow_int]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (1 + 2 * c * x ^ 2 * (b + s)⁻¹) p = y1 at *
    generalize P.pow (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) p = y2 at *
    generalize (1 + 2 * c * x ^ 2 * (b + s)⁻¹) ^ j = y3 at *
    generalize (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) ^ j = y4 at *
    generalize a ^ j = y5 at *
    field_simp

theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have L := InterpretationLaws.complexWithHeads E
    have qd := L.termIsDefined_of_defined hc.2.1
    slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at qd
    have s2 := L.root_sq _ qd
    have a0 : env "a" ≠ 0 := by grind
    have h0 : env "c" ≠ 0 := by grind
    have pn : (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
      2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
      (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) ≠ 0 := by
      rw [show (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
        2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) = 4 * env "a" * env "c" by
        linear_combination -s2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
    have b1 := inv_ne_zero (left_ne_zero_of_mul pn)
    have b2 := inv_ne_zero (right_ne_zero_of_mul pn)
    have c1 : 2 * env "c" ≠ 0 := mul_ne_zero (by norm_num) h0
    exact ⟨hF.mono fun v hv => by
        slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
        grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := 2 * env "c" * (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2)⁻¹) (mul_ne_zero c1 (by assumption))).const_add
        1).congr fun v => by
        slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting]
        ring⟩
  · have L := InterpretationLaws.complexWithHeads E
    have qd := L.termIsDefined_of_defined hc.2.1
    slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at qd
    have s2 := L.root_sq _ qd
    have a0 : env "a" ≠ 0 := by grind
    have h0 : env "c" ≠ 0 := by grind
    have pn : (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
      2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
      (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) ≠ 0 := by
      rw [show (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
        2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) = 4 * env "a" * env "c" by
        linear_combination -s2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
    have b1 := inv_ne_zero (left_ne_zero_of_mul pn)
    have b2 := inv_ne_zero (right_ne_zero_of_mul pn)
    have c1 : 2 * env "c" ≠ 0 := mul_ne_zero (by norm_num) h0
    exact ⟨hF.mono fun v hv => by
        slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
        grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := 2 * env "c" * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2)⁻¹) (mul_ne_zero c1 (by assumption))).const_add
        1).congr fun v => by
        slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting]
        ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting]))

theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b")
        (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int 2))) (.int (-1))))), (.var "p")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2)))
        (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1))
        (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int 2)))) (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  have qd := L.termIsDefined_of_defined hc.2.1
  slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting] at qd
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have s2 := L.root_sq _ qd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  obtain ⟨hU, hV⟩ := hz
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by grind
  have pr : (b + s) * (b + -1 * s) = 4 * a * c := by linear_combination -s2
  have a0 : a ≠ 0 := by grind
  have h0 : c ≠ 0 := by grind
  have pn : (b + s) * (b + -1 * s) ≠ 0 := pr ▸ mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
  have b1 := left_ne_zero_of_mul pn
  have b2 := right_ne_zero_of_mul pn
  have h1 := mul_inv_cancel₀ b1
  have h2 := mul_inv_cancel₀ b2
  have p1 : 4 * a * c * ((b + s)⁻¹ * (b + -1 * s)⁻¹) = 1 := by
    linear_combination (b + s) * (b + s)⁻¹ * h2 + h1 - (b + s)⁻¹ * (b + -1 * s)⁻¹ * pr
  have p2 : 2 * a * c * ((b + s)⁻¹ + (b + -1 * s)⁻¹) = b := by
    linear_combination -2 * a * c * (b + s)⁻¹ * h2 - 2 * a * c * (b + -1 * s)⁻¹ * h1 + b * p1
  have ev : a + b * x ^ 2 + c * x ^ 4 = a * (1 + 2 * c * x ^ 2 * (b + s)⁻¹) *
      (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) := by
    linear_combination -x ^ 2 * p2 - c * x ^ 2 ^ 2 * p1
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have m4 := L.pow.int_defined a j (by grind)
  have ej : (a + b * x ^ 2 + c * x ^ 4) ^ j = a ^ j * (1 + 2 * c * x ^ 2 * (b + s)⁻¹) ^ j *
      (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) ^ j := by
    rw [ev, mul_zpow, mul_zpow]
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b * (2 * x ^ 1) + c * (4 * x ^ 3))
      (v' := 2 * c * (2 * x ^ 1) * (b + s)⁻¹)
      (w' := 2 * c * (2 * x ^ 1) * (b + -1 * s)⁻¹) t0 u0 v0 ev (by
        linear_combination -(2 * x ^ 1) * p2 - 2 * c * x ^ 2 * (2 * x ^ 1) * p1)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    have n5 := zpow_ne_zero j a0
    rw [g1, g2, g3, L.pow.pow_int]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (1 + 2 * c * x ^ 2 * (b + s)⁻¹) p = y1 at *
    generalize P.pow (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) p = y2 at *
    generalize (1 + 2 * c * x ^ 2 * (b + s)⁻¹) ^ j = y3 at *
    generalize (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) ^ j = y4 at *
    generalize a ^ j = y5 at *
    field_simp

theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have L := InterpretationLaws.complexWithHeads E
    have qd := L.termIsDefined_of_defined hc.2.1
    slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting] at qd
    have s2 := L.root_sq _ qd
    have a0 : env "a" ≠ 0 := by grind
    have h0 : env "c" ≠ 0 := by grind
    have pn : (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
      2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
      (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) ≠ 0 := by
      rw [show (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
        2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) = 4 * env "a" * env "c" by
        linear_combination -s2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
    have b1 := inv_ne_zero (left_ne_zero_of_mul pn)
    have b2 := inv_ne_zero (right_ne_zero_of_mul pn)
    have c1 : 2 * env "c" ≠ 0 := mul_ne_zero (by norm_num) h0
    exact ⟨hF.mono fun v hv => by
        slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
        grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := 2 * env "c" * (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2)⁻¹) (mul_ne_zero c1 (by assumption))).const_add
        1).congr fun v => by
        slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting]
        ring⟩
  · have L := InterpretationLaws.complexWithHeads E
    have qd := L.termIsDefined_of_defined hc.2.1
    slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting] at qd
    have s2 := L.root_sq _ qd
    have a0 : env "a" ≠ 0 := by grind
    have h0 : env "c" ≠ 0 := by grind
    have pn : (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
      2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
      (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) ≠ 0 := by
      rw [show (env "b" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "b" ^ 2 + -1 * 4 * env "a" * env "c")
        2) * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2) = 4 * env "a" * env "c" by
        linear_combination -s2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
    have b1 := inv_ne_zero (left_ne_zero_of_mul pn)
    have b2 := inv_ne_zero (right_ne_zero_of_mul pn)
    have c1 : 2 * env "c" ≠ 0 := mul_ne_zero (by norm_num) h0
    exact ⟨hF.mono fun v hv => by
        slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting] at hv ⊢
        grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := 2 * env "c" * (env "b" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).root
        (env "b" ^ 2 + -1 * 4 * env "a" * env "c") 2)⁻¹) (mul_ne_zero c1 (by assumption))).const_add
        1).congr fun v => by
        slope_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting]
        ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting]))

end OSR.Rubi
