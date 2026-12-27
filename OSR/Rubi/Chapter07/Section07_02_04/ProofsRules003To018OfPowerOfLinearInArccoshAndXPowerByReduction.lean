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

/-! # Rubi section 7.2.4: integration by parts with arccosh

`(d + e x²)^p` with `e = -c² d` and `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂` are locally constant
factors times `(1 + c x)^p (-1 + c x)^p`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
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
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.hasDerivAt_factor_mul_weight_pow ((H.Z_slope _ z1p1).2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => (P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => -(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [wm1e, z1p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X2 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X3 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X4 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ np; ring1) | norm_num1)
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

theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, np⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hz1 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hz2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have c0 : env "c" ≠ 0 := fun h => hc.zero (by simpa [h] using hN.self_of_nhds)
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
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := IsArccoshWeightAt.of_two_linear_radicands L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  obtain ⟨z2p1, z2p1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz2 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  have D := H.hasDerivAt_factor_mul_weight_pow ((H.Z_slope _ ⟨z1p1, z2p1⟩).2) hw (0) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((2 * (env "e1" * env "e2") * (env "p" + 1))⁻¹)
  refine ⟨fun v => (P.pow (env "d1" + env "e1" * v) (env "p" + 1) * P.pow (env "d2" + env "e2" * v) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((2 * (env "e1" * env "e2") * (env "p" + 1))⁻¹),
    fun v => -(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [wm1e, z1p1e, z2p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X1 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X2 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X3 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X5 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ np; ring1) | norm_num1)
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

theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, hm, nm⟩ := hq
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
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (H.Z_slope _ z1p1) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹ * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, wm1e, z1p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3 at zz1 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X4 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X5 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    have em : env "m" = -2 * env "p" + -3 := by linear_combination hm
    rw [em] at nm
    simp only [em]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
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

theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, hm, nm⟩ := hq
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
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := IsArccoshWeightAt.of_two_linear_radicands L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1p1, z1p1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz1 (1) (by push_cast; ring : env "p" + 1 = _)
  obtain ⟨z2p1, z2p1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz2 (1) (by push_cast; ring : env "p" + 1 = _)
  have ha : P.pow (1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (1 + env "c" * t) (env "p") * I.root (1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).1 (h1 _).1).2, L.pow_half _ A0]
  have hb : P.pow (-1 + env "c" * t) (env "p" + 1 * 2⁻¹) = P.pow (-1 + env "c" * t) (env "p") * I.root (-1 + env "c" * t) 2 := by
    rw [one_mul, (L.alg.add _ _ _ (h1 _).2 (h1 _).2).2, L.pow_half _ B0]
  have ea := L.alg.ne_zero _ _ (h1 (env "p")).1
  have eb := L.alg.ne_zero _ _ (h1 (env "p")).2
  have zz1 := L.alg.ne_zero _ _ hz1
  have zz2 := L.alg.ne_zero _ _ hz2
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (H.Z_slope _ ⟨z1p1, z2p1⟩) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (((env "d1" * env "d2") * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d1" + env "e1" * v) (env "p" + 1) * P.pow (env "d2" + env "e2" * v) (env "p" + 1)) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (((env "d1" * env "d2") * env "f" * (env "m" + 1))⁻¹),
    fun v => env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹ * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, wm1e, z1p1e, z2p1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize P.pow (env "d1" + env "e1" * t) (env "p") = X3 at zz1 ⊢
    generalize P.pow (env "d2" + env "e2" * t) (env "p") = X4 at zz2 ⊢
    generalize P.pow (1 + env "c" * t) (env "p") = X5 at ea ⊢
    generalize P.pow (-1 + env "c" * t) (env "p") = X6 at eb ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 ⊢
    try simp only [h₁, h₂]
    have em : env "m" = -2 * env "p" + -3 := by linear_combination hm
    rw [em] at nm
    simp only [em]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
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

theorem rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nm⟩ := hq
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
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨xp2, xp2e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (2) (by push_cast; ring : env "m" + 2 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1m1, z1m1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz1 (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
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
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (H.Z_slope _ hz1) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d" + env "e" * v ^ 2) (env "p")) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun _ => -(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * ((P.pow (env "d" + env "e" * v ^ 2) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hz1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, xp2e, wm1e, z1m1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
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
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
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

theorem rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm⟩ := hq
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
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := IsArccoshWeightAt.of_two_linear_radicands L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨xp2, xp2e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (2) (by push_cast; ring : env "m" + 2 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  obtain ⟨z1m1, z1m1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz1 (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  obtain ⟨z2m1, z2m1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz2 (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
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
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (H.Z_slope _ ⟨hz1, hz2⟩) hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun _ => -(2 * (env "e1" * env "e2") * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * ((P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p")) * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor ⟨hz1, hz2⟩).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H
    beta_reduce
    simp only [xp1e, xp2e, wm1e, z1m1e, z2m1e, ha, hb, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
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
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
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

theorem rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
