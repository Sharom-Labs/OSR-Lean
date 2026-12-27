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

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule056TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule056TwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.app2 .mul (.int 2) (.var "n"))
        (.var "p"))), ((.app2 .add (.var "c") (.app2 .mul (.var "a")
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule056TwoBinomialPowersRewriting.conditions F' rubi01_02_03_03Rule056TwoBinomialPowersRewriting.result rubi01_02_03_03Rule056TwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "mn2" = mn2, env "n" = n, env
      "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-2) * n) = mn2 := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (((2 * n) * p)) (P.pow x (((2 * n) * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-2)).congr (b := ((-2) * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (((a0.zpow L j1).zpow L (-2)).add L a1).congr
      (b := ((2 * n) * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a1.zpow L (-1)).congr (b := (((-2) * n) * p)) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-2))).congr
      (b := (((-2) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((c + (a * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((c + (a * P.pow (x) ((2 * n))))) (p)
      (P.pow ((c + (a * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d8, w8⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d9 := v00.1
  have e0 : (a + (c * P.pow (x) (((-2) * n)))) = P.pow x (((-2) * n)) *
      ((c + (a * P.pow (x) ((2 * n))))) := by
    try simp only [w2, w3, w4, w5, w6, w7]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (((2 * n) * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a + (c * P.pow (x) (((-2) * n))))) (p)
      (P.pow ((a + (c * P.pow (x) (((-2) * n))))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d10 := u00.1
  obtain ⟨d11, w11⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((c * (((-2) * n) * P.pow x (((-2) * n) + -1)))) *
      ((a + (c * P.pow (x) (((-2) * n)))))⁻¹ = ((((-1) * 2) * n)) * x⁻¹ +
      ((a * ((2 * n) * P.pow x ((2 * n) + -1)))) * ((c + (a * P.pow (x) ((2 * n)))))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w3, w4, w5, w6, w7]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (((2 * n) * p)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * P.pow (x) (((-2) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w11 ⊢
    generalize (c + (a * P.pow (x) ((2 * n)))) = v0b at *
    try simp only [w2, w3, w4, w5, w6, w7, w8, w11, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w4, w5, w6, w7, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (((2 * n) * p)) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_03Rule056TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule056TwoBinomialPowersRewriting.body rubi01_02_03_03Rule056TwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_03Rule056TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-2) * (env "n")))
          (by grind)).zpow L (-1)).congr (by push_cast; ring)).1
      all_goals try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (2 * (env "n"))) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := ((-2) * (env "n")))
          (by grind)).zpow L (-1)).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "a")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_03Rule056TwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule056TwoBinomialPowersRewriting.heads rubi01_02_03_03Rule056TwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule056TwoBinomialPowersRewriting.heads]) rubi01_02_03_03Rule056TwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_03Rule056TwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_03Rule056TwoBinomialPowersRewriting]))

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule056TwoBinomialPowersRewriting.heads rubi01_02_03_03Rule056TwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule056TwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "mn" = mn, env "n"
      = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.zpow L (-1)).congr (b := (((-1) * n) * p)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  have o0 : ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n))) =
      ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := by
    simp only [w2, w3, w4, w5, w6, w7, w8]
    all_goals first | (field_simp; done) | (field_simp; ring1) | grind
  simp only [o0] at hF ⊢
  have dv00 : P.powDefined (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)
      (P.pow (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) = P.pow x (((-1) * n)) *
      (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) := by
    try simp only [w2, w3, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)
      (P.pow (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * ((-1) * (P.pow (x) (n)) ^ (-2 : ℤ) * (n * P.pow x (n + -1)))) +
      (c * (n * P.pow x (n + -1))))) * (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))))⁻¹ =
      (((-1) * n)) * x⁻¹ + (((a * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) * (((b + (a * P.pow (x) (n))) +
      (c * P.pow (x) ((2 * n)))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w3, w4, w5, w6, w7, w8]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize ((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = v0b at *
    try simp only [w2, w3, w4, w5, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg,
      zpow_ofNat, pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (2)).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := (env "n")) ((env "b")) (b := (env "a"))
        (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (2)).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting]))

theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

end OSR.Rubi
