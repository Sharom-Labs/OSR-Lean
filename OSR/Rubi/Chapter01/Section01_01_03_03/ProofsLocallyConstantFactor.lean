module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.1.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_03Rule073TwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_03Rule073TwoBinomialPowersRewriting.conditions rubi01_01_03_03Rule073TwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "q"))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule073TwoBinomialPowersRewriting.conditions F' rubi01_01_03_03Rule073TwoBinomialPowersRewriting.result rubi01_01_03_03Rule073TwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "mn" = mn, env "n" = n, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((d + (c * P.pow (x) (n)))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((d + (c * P.pow (x) (n)))) (q) (P.pow ((d + (c * P.pow (x) (n)))) (q)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d8 := v00.1
  have e0 : (c + (d * P.pow (x) (((-1) * n)))) = P.pow x (((-1) * n)) * ((d + (c * P.pow (x) (n))))
      := by
    try simp only [w2, w3, w5, w6]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * q)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c + (d * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((c + (d * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((d * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((c + (d * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ + ((c * (n * P.pow x (n + -1)))) *
      ((d + (c * P.pow (x) (n))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w3, w5, w6]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (d + (c * P.pow (x) (n))) = v0b at *
    try simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_03_03Rule073TwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_03Rule073TwoBinomialPowersRewriting.conditions rubi01_01_03_03Rule073TwoBinomialPowersRewriting.body rubi01_01_03_03Rule073TwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting] at hc'
  simp only [rubi01_01_03_03Rule073TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_03_03Rule073TwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_03Rule073TwoBinomialPowersRewriting.heads rubi01_01_03_03Rule073TwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule073TwoBinomialPowersRewriting.heads]) rubi01_01_03_03Rule073TwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_03Rule073TwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_03Rule073TwoBinomialPowersRewriting]))

theorem rubi01_01_03_03Rule073TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule073TwoBinomialPowersRewriting.heads rubi01_01_03_03Rule073TwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Rule073TwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.conditions rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "q"))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.conditions F' rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.result rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "mn" = mn, env "n" = n, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((d + (c * P.pow (x) (n)))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((d + (c * P.pow (x) (n)))) (q) (P.pow ((d + (c * P.pow (x) (n)))) (q)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d8 := v00.1
  have e0 : (c + (d * P.pow (x) (((-1) * n)))) = P.pow x (((-1) * n)) * ((d + (c * P.pow (x) (n))))
      := by
    try simp only [w2, w3, w5, w6]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * q)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c + (d * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((c + (d * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((d * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((c + (d * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ + ((c * (n * P.pow x (n + -1)))) *
      ((d + (c * P.pow (x) (n))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w3, w5, w6]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (d + (c * P.pow (x) (n))) = v0b at *
    try simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * q)) = y1 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.conditions rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.body rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting] at hc'
  simp only [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.heads rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.heads]) rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting]))

theorem rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.heads rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_holds_off_all_cuts

end OSR.Rubi
