module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedArccosh
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: integration by parts with arccosh, the exponent of `a + b arccosh(c x)` rises

`(d + e x²)^p` with `e = -c² d` and `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂` are locally constant
factors times `(1 + c x)^p (-1 + c x)^p`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, hm, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne_zero g2 A0
  have b1 := L.root_ne_zero g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eY : env "d" + env "e" * t ^ 2 = -(env "d" * (I.root (1 + env "c" * t) 2 ^ 2 * I.root (-1 + env "c" * t) 2 ^ 2)) := by
    rw [a2, b2]
    linear_combination t ^ 2 * he
  have y1 := L.pow.ne_zero _ _ hz1
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm1, xm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wp1, wp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p") = P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (1 + env "c" * t) 2 := by
    rw [← L.pow_half _ A0, ← (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2]
    congr 1
    ring
  have hb : P.pow (-1 + env "c" * t) (env "p") = P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (-1 + env "c" * t) 2 := by
    rw [← L.pow_half _ B0, ← (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2]
    congr 1
    ring
  have ea := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (sS.mul (H.Z_slope _ hz1)) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (P.pow (env "d" + env "e" * v ^ 2) (env "p"))) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹ * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS
    beta_reduce
    simp only [xm1e, wp1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X5 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    have em : env "m" = -2 * env "p" + -1 := by linear_combination hm
    simp only [em]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, hm, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne_zero g2 A0
  have b1 := L.root_ne_zero g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eU : env "d1" + env "e1" * t = env "d1" * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [a2, h₁]
    ring
  have eV : env "d2" + env "e2" * t = -(env "d2" * I.root (-1 + env "c" * t) 2 ^ 2) := by
    rw [b2, h₂]
    ring
  have y1 := L.pow.ne_zero _ _ hz1
  have y2 := L.pow.ne_zero _ _ hz2
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := IsArccoshWeightAt.of_two_linear_radicands L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xm1, xm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wp1, wp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p") = P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (1 + env "c" * t) 2 := by
    rw [← L.pow_half _ A0, ← (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2]
    congr 1
    ring
  have hb : P.pow (-1 + env "c" * t) (env "p") = P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (-1 + env "c" * t) 2 := by
    rw [← L.pow_half _ B0, ← (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2]
    congr 1
    ring
  have ea := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (sS.mul (H.Z_slope _ ⟨hz1, hz2⟩)) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p"))) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹ * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS
    beta_reduce
    simp only [xm1e, wp1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X3 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X4 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X5 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X6 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [h₁, h₂]
    have em : env "m" = -2 * env "p" + -1 := by linear_combination hm
    simp only [em]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule032XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne_zero g2 A0
  have b1 := L.root_ne_zero g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eY : env "d" + env "e" * t ^ 2 = -(env "d" * (I.root (1 + env "c" * t) 2 ^ 2 * I.root (-1 + env "c" * t) 2 ^ 2)) := by
    rw [a2, b2]
    linear_combination t ^ 2 * he
  have y1 := L.pow.ne_zero _ _ hz1
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm1, xm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wp1, wp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p") = P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (1 + env "c" * t) 2 := by
    rw [← L.pow_half _ A0, ← (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2]
    congr 1
    ring
  have hb : P.pow (-1 + env "c" * t) (env "p") = P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (-1 + env "c" * t) 2 := by
    rw [← L.pow_half _ B0, ← (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2]
    congr 1
    ring
  have ea := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (sS.mul (H.Z_slope _ hz1)) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (P.pow (env "d" + env "e" * v ^ 2) (env "p"))) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹ * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹),
    fun v => -(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS
    beta_reduce
    simp only [xm1e, xp1e, wp1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X5 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, hp, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have t0 : t ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  obtain ⟨h1, h2, h3, h4⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  obtain ⟨g1, g2, A0⟩ := hc.root _ hN.self_of_nhds
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne_zero g2 A0
  have b1 := L.root_ne_zero g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eU : env "d1" + env "e1" * t = env "d1" * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [a2, h₁]
    ring
  have eV : env "d2" + env "e2" * t = -(env "d2" * I.root (-1 + env "c" * t) 2 ^ 2) := by
    rw [b2, h₂]
    ring
  have y1 := L.pow.ne_zero _ _ hz1
  have y2 := L.pow.ne_zero _ _ hz2
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := IsArccoshWeightAt.of_two_linear_radicands L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xm1, xm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wp1, wp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p") = P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (1 + env "c" * t) 2 := by
    rw [← L.pow_half _ A0, ← (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2]
    congr 1
    ring
  have hb : P.pow (-1 + env "c" * t) (env "p") = P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * I.root (-1 + env "c" * t) 2 := by
    rw [← L.pow_half _ B0, ← (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2]
    congr 1
    ring
  have ea := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p" + -1 * 1 * 2⁻¹)).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  obtain ⟨jj, hj⟩ := hp
  have hj1 : env "p" + -1 * 1 * 2⁻¹ = ((jj - 1 : ℤ) : 𝕜) := by
    push_cast
    rw [← hj]
    field_simp
    ring
  have eP : -1 + env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (-1 + env "c" * t) := by ring
  have hP : P.powDefined (-1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) := by
    rw [hj1, eP]
    exact L.pow.int_defined _ _ (mul_ne_zero A0 B0)
  have hPe : P.pow (-1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) =
      P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) * P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) := by
    rw [hj1, eP, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (sS.mul (H.Z_slope _ ⟨hz1, hz2⟩)) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p"))) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹ * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹),
    fun v => -(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS
    beta_reduce
    simp only [hPe, xm1e, xp1e, wp1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X3 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X4 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X5 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p" + -1 * 1 * 2⁻¹) = X6 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
    ring
  all_goals
    have hD := hN.self_of_nhds
    clear hF hN
    try simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0), OfNat.ofNat_ne_zero, false_or, not_or]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | exact .inr (by assumption)
      | exact .inr (h1 _).1
      | exact .inr (h1 _).2
      | exact L.alg.ne_zero _ _ (h1 _).1
      | exact L.alg.ne_zero _ _ (h1 _).2
      | tauto

theorem rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule034XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
