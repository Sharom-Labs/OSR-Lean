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

/-! # Rubi section 7.2.4: integration by parts with arccosh and square roots

`(d + e x²)^p` with `e = -c² d` and `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂` are locally constant
factors times `(1 + c x)^p (-1 + c x)^p`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm, k1, k2⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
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
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := by
    rw [eU]
    exact mul_ne_zero k1 (pow_ne_zero 2 a0)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := by
    rw [eV]
    exact neg_ne_zero.2 (mul_ne_zero k2 (pow_ne_zero 2 b1))
  have sR := hasLogarithmicDerivativeAt_root_linear_mul_root_linear hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have z1 := L.root_ne_zero hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne_zero hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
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
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx sR hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(env "c" ^ 2 * (env "f" ^ 2 * (env "m" + 1))⁻¹) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xp1e, xp2e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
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

theorem rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule014XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nm, d0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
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
  have y1 : (env "d" + env "e" * t ^ 2) ≠ 0 := by
    rw [eY]
    exact neg_ne_zero.2 (mul_ne_zero d0 (mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 b1)))
  have sR := hasLogarithmicDerivativeAt_root_quadratic hc ic L c0 hN he hr1 y1
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have z1 := L.root_ne_zero hr1 y1
  have q1 := L.root_sq _ hr1
  replace q1 := q1.trans eY
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx sR hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (I.root (env "d" + env "e" * v ^ 2) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹) * ((I.root (env "d" + env "e" * v ^ 2) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(env "m" + 2)⁻¹ * ((I.root (env "d" + env "e" * v ^ 2) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xp1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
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

theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule015XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm, k1, k2⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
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
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := by
    rw [eU]
    exact mul_ne_zero k1 (pow_ne_zero 2 a0)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := by
    rw [eV]
    exact neg_ne_zero.2 (mul_ne_zero k2 (pow_ne_zero 2 b1))
  have sR := hasLogarithmicDerivativeAt_root_linear_mul_root_linear hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have z1 := L.root_ne_zero hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne_zero hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
  have H := IsArccoshWeightAt.of_two_linear_radicands L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx sR hw (1) (0) (by push_cast; ring : env "m" + 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2))⁻¹),
    fun v => -(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹) * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹),
    fun v => -(env "m" + 2)⁻¹ * ((I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    (((sR.mul sS.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    (((sR.mul sS.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xp1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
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

theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.heads], fun E _ =>
    rubi07_02_04Rule016XPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.conditions rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.body rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.result rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nm⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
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
  have y1 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.radicand_ne_zero_of_root_ne_zero hr1 (by tauto)
  have sR := hasLogarithmicDerivativeAt_root_quadratic hc ic L c0 hN he hr1 y1
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have z1 := L.root_ne_zero hr1 y1
  have q1 := L.root_sq _ hr1
  replace q1 := q1.trans eY
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm2, xm2e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)
  obtain ⟨xm1, xm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx sR hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * (env "e" * env "m")⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (I.root (env "d" + env "e" * v ^ 2) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * (env "e" * env "m")⁻¹),
    fun v => -(env "b" * env "f" * env "n" * (env "c" * env "m")⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹),
    fun _ => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * env "m")⁻¹, _,
    fun v z₁ z₂ => by ring, D,
    (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm2e, xm1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
    try simp only [a2, b2, q1, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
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

theorem rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_02_04Rule037XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.conditions rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.body rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.result rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nm⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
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
  have hrr : (I.root (env "d1" + env "e1" * t) 2 * I.root (env "d2" + env "e2" * t) 2) ≠ 0 := by tauto
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := ic.radicand_ne_zero_of_root_ne_zero hr1 (left_ne_zero_of_mul hrr)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := ic.radicand_ne_zero_of_root_ne_zero hr2 (right_ne_zero_of_mul hrr)
  have sR := hasLogarithmicDerivativeAt_root_linear_mul_root_linear hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have z1 := L.root_ne_zero hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne_zero hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
  have k1 : env "d1" ≠ 0 := fun h => y1 (by rw [eU, h]; ring)
  have k2 : env "d2" ≠ 0 := fun h => y2 (by rw [eV, h]; ring)
  have H := IsArccoshWeightAt.of_two_linear_radicands L hc c0 hN h₁ h₂ y1 y2 (L.pow.ne_zero _ _ hw)
  have E1 : env "e1" ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero c0 k1
  have E2 : env "e2" ≠ 0 := by
    rw [h₂]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) c0) k2
  obtain ⟨xm2, xm2e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)
  obtain ⟨xm1, xm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wm1, wm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx sR hw (-1) (0) (by push_cast; ring : env "m" + -1 * 1 = _) (by push_cast; ring : env "n" = _)
  replace D := D.mul_const (env "f" * ((env "e1" * env "e2") * env "m")⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") * (env "f" * ((env "e1" * env "e2") * env "m")⁻¹),
    fun v => -(env "b" * env "f" * env "n" * (env "c" * env "m")⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹),
    fun _ => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * env "m")⁻¹, _,
    fun v z₁ z₂ => by ring, D,
    (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm2e, xm1e, wm1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nm; ring1) | norm_num1)
    try simp only [a2, b2, q1, q2, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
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

theorem rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads], fun E _ =>
    rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads], fun E _ =>
    rubi07_02_04Rule038XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.conditions rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.body rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.result rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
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
  have y1 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.radicand_ne_zero_of_root_ne_zero hr1 (by tauto)
  have sR := hasLogarithmicDerivativeAt_root_quadratic hc ic L c0 hN he hr1 y1
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have z1 := L.root_ne_zero hr1 y1
  have q1 := L.root_sq _ hr1
  replace q1 := q1.trans eY
  have d0 : env "d" ≠ 0 := fun h => y1 (by rw [eY, h]; ring)
  have H := IsArccoshWeightAt.of_quadratic_radicand L hc c0 hN he y1 (L.pow.ne_zero _ _ hw)
  have E0 : env "e" ≠ 0 := by
    rw [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  obtain ⟨xm1, xm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨wp1, wp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (sS.mul sR.inv) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => -(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm1e, wp1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at z1 q1 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eY]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q1 ⊢
    try simp only [show env "e" = -(env "c" ^ 2 * env "d") by linear_combination he]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, q1, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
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

theorem rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_02_04Rule043XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.conditions rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.body rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.result rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨h₁, h₂, nn, b0⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have hr1 : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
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
  have hrr : (I.root (env "d1" + env "e1" * t) 2 * I.root (env "d2" + env "e2" * t) 2) ≠ 0 := by tauto
  have y1 : (env "d1" + env "e1" * t) ≠ 0 := ic.radicand_ne_zero_of_root_ne_zero hr1 (left_ne_zero_of_mul hrr)
  have y2 : (env "d2" + env "e2" * t) ≠ 0 := ic.radicand_ne_zero_of_root_ne_zero hr2 (right_ne_zero_of_mul hrr)
  have sR := hasLogarithmicDerivativeAt_root_linear_mul_root_linear hc ic L c0 hN h₁ h₂ hr1 hr2 y1 y2
  have sS := hc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hN
  have z1 := L.root_ne_zero hr1 y1
  have q1 := L.root_sq _ hr1
  have z2 := L.root_ne_zero hr2 y2
  have q2 := L.root_sq _ hr2
  replace q1 := q1.trans eU
  replace q2 := q2.trans eV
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
  have D := H.hasDerivAt_pow_mul_factor_mul_weight_pow hx (sS.mul sR.inv) hw (0) (1) (by push_cast; ring : env "m" = _) (by push_cast; ring : env "n" + 1 = _)
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => -(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear hF ht hN D H sS sR
    beta_reduce
    simp only [xm1e, wp1e, zpow_neg, zpow_one, zpow_zero, zpow_ofNat]
    generalize P.pow (env "f" * t) (env "m") = X1 at ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = X2 at ⊢
    generalize I.root (env "d1" + env "e1" * t) 2 = X3 at z1 q1 ⊢
    generalize I.root (env "d2" + env "e2" * t) 2 = X4 at z2 q2 ⊢
    have W0 := L.pow.ne_zero _ _ hw
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at W0 ⊢
    try simp only [eU, eV]
    generalize I.root (1 + env "c" * t) 2 = A at a0 a2 q1 ⊢
    generalize I.root (-1 + env "c" * t) 2 = B at b1 b2 q2 ⊢
    try simp only [h₁, h₂]
    field_simp (disch := first | assumption | (refine ne_of_eq_of_ne ?_ nn; ring1) | norm_num1)
    try simp only [a2, b2, q1, q2, cube_eq_mul_of_sq_eq a2, cube_eq_mul_of_sq_eq b2, pow_four_eq_sq_of_sq_eq a2, pow_four_eq_sq_of_sq_eq b2]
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

theorem rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads], fun E _ =>
    rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads], fun E _ =>
    rubi07_02_04Rule044XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
