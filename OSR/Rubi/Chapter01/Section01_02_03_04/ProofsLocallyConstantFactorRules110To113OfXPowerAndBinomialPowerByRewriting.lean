module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-!
# Rubi section 1.2.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "mn" = mn, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2⟩ := hc
  subst hj1
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : ((-1) * n) = mn := q2.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d2 := a0.1
  obtain ⟨d3, w3⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.add L ((PowerEquals.int L x0 j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d5 := a1.1
  have e0 : (f * x) = (f) * x := by
    try simp only [w1, w3, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c71 := L.pow.int_defined (f) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w7 ⊢
    try simp only [w1, w3, w4, w7, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, w3, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn"
      = mn, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * p)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  have o0 : ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n))) =
      ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := by
    simp only [w3, w4, w5, w6, w7, w8, w9]
    all_goals first | (field_simp; done) | (field_simp; ring1) | grind
  simp only [o0] at hF ⊢
  have dv00 : P.powDefined (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)
      (P.pow (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d10, w10⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d11 := v00.1
  have e0 : ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) = P.pow x (((-1) * n)) *
      (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) := by
    try simp only [w3, w4, w5, w6, w7, w8, w9]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * p)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)
      (P.pow (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d12 := u00.1
  obtain ⟨d13, w13⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * ((-1) * (P.pow (x) (n)) ^ (-2 : ℤ) * (n * P.pow x (n + -1)))) +
      (c * (n * P.pow x (n + -1))))) * (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))))⁻¹ =
      (((-1) * n)) * x⁻¹ + (((a * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) * (((b + (a * P.pow (x) (n))) +
      (c * P.pow (x) ((2 * n)))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7, w8, w9]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * p)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w13 ⊢
    generalize ((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w9, w10, w13, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, w8, w9, one_zpow, zpow_neg_one, inv_zpow, zpow_neg,
      zpow_ofNat, pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * p)) = y2 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (2)).congr (by push_cast; ring)).1
      all_goals try grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := (env "n")) ((env "b")) (b := (env "a"))
        (c := (env "c")) (by simp_all) (by simp_all)
      (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hv
      all_goals have L := InterpretationLaws.complexWithHeads E
      all_goals have b0 : (PowerExtension.complexWithHeads E).powDefined v ((2 * (env "n"))) :=
        (((PowerEquals.self (P := PowerExtension.complexWithHeads E) (x := v) (a := (env "n")) (by grind)).zpow
          L (2)).congr (by push_cast; ring)).1
      grind)).congr fun v => by
      slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]))

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

end OSR.Rubi
