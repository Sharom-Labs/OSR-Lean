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

theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "p"))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.conditions F' rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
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

theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] at hc'
  simp only [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.heads rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.heads]) rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting]))

theorem rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))
        (.pow (.var "e") (.int (-1))))), (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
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

theorem rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "d") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting]))

end OSR.Rubi
