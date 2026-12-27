module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.2.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_03Rule052TwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule052TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule052TwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "mn")), ((.var "x"), (.app2 .mul (.var "mn") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d")
        (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1))))),
        (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule052TwoBinomialPowersRewriting.conditions F' rubi01_02_03_03Rule052TwoBinomialPowersRewriting.result rubi01_02_03_03Rule052TwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "mn" = mn, env "n2" = n2, env
      "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4⟩ := hc
  subst hj1
  obtain rfl : ((-2) * mn) = n2 := q1.symm
  have a0 : PowerEquals P x (mn) (P.pow x (mn)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((mn * q)) (P.pow x ((mn * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-2)).congr (b := ((-2) * mn)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := ((a0.zpow L j1).add L (a1.zpow L (-1))).congr
      (b := (((-1) * mn) * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a0.zpow L (-1)).congr (b := ((-1) * mn)) (by push_cast; ring)
  have d5 := a1.1
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (mn + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * mn) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q)
      (P.pow ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) (q)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d8, w8⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d9 := v00.1
  have e0 : (d + (e * P.pow (x) (mn))) = (e) * P.pow x (mn) *
      ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹))) := by
    try simp only [w2, w3, w4, w6, w7]
    all_goals try generalize P.pow x (mn) = y0 at *
    all_goals try generalize P.pow x ((mn * q)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d + (e * P.pow (x) (mn)))) (q) (P.pow ((d + (e * P.pow (x) (mn)))) (q))
      := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d10 := u00.1
  obtain ⟨d11, w11⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((e * (mn * P.pow x (mn + -1)))) * ((d + (e * P.pow (x) (mn))))⁻¹ = (mn) * x⁻¹ +
      (((d * (((-1) * mn) * P.pow x (((-1) * mn) + -1))) * (e)⁻¹)) *
      ((1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w3, w4, w6, w7]
    try generalize P.pow x (mn) = y0 at *
    try generalize P.pow x ((mn * q)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c111 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d + (e * P.pow (x) (mn))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w11 ⊢
    generalize (1 + ((d * P.pow (x) (((-1) * mn))) * (e)⁻¹)) = v0b at *
    try simp only [w2, w3, w4, w6, w7, w8, w11, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w4, w6, w7, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (mn) = y0 at *
    try generalize P.pow x ((mn * q)) = y1 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_03Rule052TwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_03Rule052TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule052TwoBinomialPowersRewriting.body rubi01_02_03_03Rule052TwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_03Rule052TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v (((-1) * (env "mn"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "mn")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      all_goals try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := ((-1) * (env "mn"))) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v (((-1) * (env "mn"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "mn")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "d") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi01_02_03_03Rule052TwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_03Rule052TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule052TwoBinomialPowersRewriting.heads rubi01_02_03_03Rule052TwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule052TwoBinomialPowersRewriting.heads]) rubi01_02_03_03Rule052TwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_03Rule052TwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_03Rule052TwoBinomialPowersRewriting]))

theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.app2 .mul (.int 2) (.var "n"))
        (.var "p"))), ((.app2 .add (.app2 .add (.var "c")
        (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
        (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "mn" = mn, env
      "mn2" = mn2, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  obtain rfl : (2 * ((-1) * n)) = mn2 := q2.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (((2 * n) * p)) (P.pow x (((2 * n) * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a0.zpow L (-2)).congr (b := ((-2) * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (((a0.zpow L j1).zpow L (-2)).add L a1).congr
      (b := ((2 * n) * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := (a1.zpow L (-1)).congr (b := (((-2) * n) * p)) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).congr
      (b := (((-2) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d10, w10⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  obtain ⟨d11, w11⟩ := (a0.zpow L (-2)).congr (b := (2 * ((-1) * n))) (by push_cast; ring)
  obtain ⟨d12, w12⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).congr
      (b := ((2 * ((-1) * n)) + (-1))) (by push_cast; ring)
  have o0 : ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) ((2 * ((-1) * n))))) =
      ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (((-2) * n)))) := by
    simp only [w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
    all_goals first | (field_simp; done) | (field_simp; ring1) | grind
  simp only [o0] at hF ⊢
  have dv00 : P.powDefined (((c + (b * P.pow (x) (n))) + (a * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((c + (b * P.pow (x) (n))) + (a * P.pow (x) ((2 * n))))) (p)
      (P.pow (((c + (b * P.pow (x) (n))) + (a * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d13, w13⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d14 := v00.1
  have e0 : ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (((-2) * n)))) = P.pow x
      (((-2) * n)) * (((c + (b * P.pow (x) (n))) + (a * P.pow (x) ((2 * n))))) := by
    try simp only [w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (((2 * n) * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (((-2) * n))))) (p)
      (P.pow (((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (((-2) * n))))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d15 := u00.1
  obtain ⟨d16, w16⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * (((-1) * n) * P.pow x (((-1) * n) + -1))) +
      (c * (((-2) * n) * P.pow x (((-2) * n) + -1))))) *
      (((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (((-2) * n)))))⁻¹ = ((((-1) * 2) * n)) *
      x⁻¹ + (((b * (n * P.pow x (n + -1))) + (a * ((2 * n) * P.pow x ((2 * n) + -1))))) *
      (((c + (b * P.pow (x) (n))) + (a * P.pow (x) ((2 * n)))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (((2 * n) * p)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (((-2) * n))))
      := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w16 ⊢
    generalize ((c + (b * P.pow (x) (n))) + (a * P.pow (x) ((2 * n)))) = v0b at *
    try simp only [w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w16, L.pow.pow_int,
      zpow_neg_one]
    simp only [z01, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, one_zpow, zpow_neg_one, inv_zpow,
      zpow_neg, zpow_ofNat, pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (((2 * n) * p)) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-2) * (env "n")))
          (by grind)).zpow L (-1)).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := (env "n")) ((env "c")) (b := (env "b"))
        (c := (env "a")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-2) * (env "n")))
          (by grind)).zpow L (-1)).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts

end OSR.Rubi
