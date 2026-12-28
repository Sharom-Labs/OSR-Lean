module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter09.Section09_03.StatedRules009To068
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 9.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule066FunctionTimesTrinomialPowerRewriting.conditions rubi09_03Rule066FunctionTimesTrinomialPowerRewriting.body rubi09_03Rule066FunctionTimesTrinomialPowerRewriting.result rubi09_03Rule066FunctionTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi09_03Rule066FunctionTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p, env "u"
      = u at *
  obtain ⟨rfl, _, ⟨k, hk⟩, _⟩ := hc
  obtain ⟨⟨hx, -⟩, hd⟩ := hF
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have hx0 := L.pow.ne_zero _ _ hx
  have hx4 := L.pow_sub_one (p := n) hx0
  have hx5 := L.pow_sub_one (p := 2 * n) hx0
  have e : 4 * c * (a + b * P.pow x n + c * P.pow x (2 * n)) = (b + 2 * c * P.pow x n) ^ 2 := by
    grind
  have h4 : (4 : 𝕜) * c ≠ 0 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h5⟩ := L.pow_eq_root_div_mul_square_pow_half_integer (p := p) hk h4 hd e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_real : rubi09_03Rule066FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.real)

theorem rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi09_03Rule066FunctionTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex :=
  rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complex)

theorem rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_complex : rubi09_03Rule066FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts

theorem rubi09_03Rule049FunctionTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.conditions rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n")))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.conditions F' rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.result rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi09_03Rule049FunctionTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (x) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (x) (n)))) (2 * p))⁻¹ * P.pow ((b + ((2 * c) * P.pow (x) (n))))
      (2 * p) = P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := ((2 * c) * (n * P.pow x (n + -1)))) u0 w0 e0
      (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (I.ext.fn "u" [x]) * h5

theorem rubi09_03Rule049FunctionTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.conditions rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.body rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi09_03Rule049FunctionTimesTrinomialPowerRewriting] at hc'
  simp only [rubi09_03Rule049FunctionTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi09_03Rule049FunctionTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi09_03Rule049FunctionTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi09_03Rule049FunctionTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi09_03Rule049FunctionTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.heads rubi09_03Rule049FunctionTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi09_03Rule049FunctionTimesTrinomialPowerRewriting.heads]) rubi09_03Rule049FunctionTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi09_03Rule049FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi09_03Rule049FunctionTimesTrinomialPowerRewriting]))

theorem rubi09_03Rule043FunctionTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi09_03Rule043FunctionTimesBinomialPowerRewriting.conditions rubi09_03Rule043FunctionTimesBinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a")
        (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule043FunctionTimesBinomialPowerRewriting.conditions F' rubi09_03Rule043FunctionTimesBinomialPowerRewriting.result rubi09_03Rule043FunctionTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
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

theorem rubi09_03Rule043FunctionTimesBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi09_03Rule043FunctionTimesBinomialPowerRewriting.conditions rubi09_03Rule043FunctionTimesBinomialPowerRewriting.body rubi09_03Rule043FunctionTimesBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hc'
  simp only [rubi09_03Rule043FunctionTimesBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v (((-1) * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      all_goals try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := ((-1) * (env "n"))) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v (((-1) * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "a") * ((env "b"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi09_03Rule043FunctionTimesBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi09_03Rule043FunctionTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule043FunctionTimesBinomialPowerRewriting.heads rubi09_03Rule043FunctionTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi09_03Rule043FunctionTimesBinomialPowerRewriting.heads]) rubi09_03Rule043FunctionTimesBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi09_03Rule043FunctionTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi09_03Rule043FunctionTimesBinomialPowerRewriting]))

end OSR.Rubi
