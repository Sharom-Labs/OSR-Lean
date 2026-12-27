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

/-! # Rubi section 7.2.4: integration by parts with arccosh and an integer power of `d + e x²`

`(d + e x²)^p = (-d)^p (1 + c x)^p (-1 + c x)^p` for an integer `p` and `e = -c² d`. The exponent of
`a + b arccosh(c x)` is 1, and the points where this term is 0 are not left out. Over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.heads : List HeadSemantics := []

theorem rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.conditions rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.body rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.result rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hq t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction] at hq hF ht ⊢
  read_rule at hq hF ht ⊢
  obtain ⟨he, ⟨j, hj⟩, nm⟩ := hq
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hz : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  clear hF ht
  have hf := hN.self_of_nhds
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have x0 := L.pow.ne_zero _ _ hx
  have f0 := left_ne_zero_of_mul x0
  have t0 := right_ne_zero_of_mul x0
  have y0 := L.pow.ne_zero _ _ hz
  obtain ⟨h1, h2, h3, -⟩ := cc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have a0 := L.root_ne_zero g2 A0
  have b1 := L.root_ne_zero g1 B0
  have a2 := L.root_sq _ g2
  have b2 := L.root_sq _ g1
  have eY : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by
    linear_combination t ^ 2 * he
  have d0 : -1 * env "d" ≠ 0 := left_ne_zero_of_mul (eY ▸ y0)
  have H := IsArccoshWeightAt.of_quadratic_radicand (a := 1) (b := 0) L cc c0 hN he y0 (by simp)
  obtain ⟨xp1, xp1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)
  obtain ⟨xp2, xp2e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 2 (by push_cast; ring : env "m" + 2 = _)
  obtain ⟨zm1, zm1e⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hz (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have half : ∀ u, P.powDefined u (env "p" + -1 * 1 * 2⁻¹) → I.rootDefined u 2 → u ≠ 0 →
      P.pow u (env "p" + -1 * 1 * 2⁻¹) = u ^ j * (I.root u 2)⁻¹ := fun u hu hr u0 => by
    have h := (L.alg.add _ _ (2⁻¹ : 𝕜) hu (L.root_pow _ _ hr u0)).2
    rw [L.pow_half _ u0, show env "p" + -1 * 1 * 2⁻¹ + 2⁻¹ = (j : 𝕜) by rw [← hj]; ring, L.pow.pow_int] at h
    rw [h, mul_inv_cancel_right₀ (L.root_ne_zero hr u0)]
  have ha := half _ (h1 _).1 g2 A0
  have hb := half _ (h1 _).2 g1 B0
  have dK : P.powDefined (-1 * env "d") (env "p") := hj ▸ L.pow.int_defined _ _ d0
  have eK : P.pow (-1 * env "d") (env "p") * ((1 + env "c" * t) ^ j * (-1 + env "c" * t) ^ j) =
      P.pow (env "d" + env "e" * t ^ 2) (env "p") := by
    rw [hj, L.pow.pow_int, L.pow.pow_int, eY, mul_zpow (-1 * env "d"), mul_zpow (1 + env "c" * t)]
  have dW : HasDerivAt (fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v))
      (env "b" * ((I.root (-1 + env "c" * t) 2)⁻¹ * (I.root (1 + env "c" * t) 2)⁻¹ * env "c")) t :=
    (((cc.arccosh _ hf B0).comp t (by simpa using (hasDerivAt_id' t).const_mul (env "c") :
      HasDerivAt (fun v => env "c" * v) (env "c") t)).const_mul (env "b")).const_add (env "a")
  have sx := ((IsInverseFunctionWeightAt.hasLogarithmicDerivativeAt_mul_variable f0 t0).pow L xp1).mul (H.Z_slope _ hz)
  have D := (sx.2.fun_mul dW).mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") *
      (env "a" + env "b" * I.fn .arccosh (env "c" * v)) * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "c" * P.pow (-1 * env "d") (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * 2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹, _,
    fun v z₁ z₂ => by ring, D, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D dW sx H hN
    beta_reduce
    simp only [ha, hb, xp1e, xp2e, zm1e, zpow_neg, zpow_ofNat]
    rw [← eK]
    generalize P.pow (env "f" * t) (env "m") = X at *
    generalize P.pow (-1 * env "d") (env "p") = D at *
    generalize (1 + env "c" * t) ^ j = u1 at *
    generalize (-1 + env "c" * t) ^ j = u2 at *
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at *
    have e0 : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he
    have d1 : env "d" ≠ 0 := right_ne_zero_of_mul d0
    have eY2 : env "d" + env "e" * t ^ 2 =
        -1 * env "d" * (I.root (1 + env "c" * t) 2 ^ 2 * I.root (-1 + env "c" * t) 2 ^ 2) := by rw [a2, b2, eY]
    rw [eY2, e0]
    generalize I.root (1 + env "c" * t) 2 = A at *
    generalize I.root (-1 + env "c" * t) 2 = B at *
    field_simp
    try simp only [a2, b2]
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (h1 _).1
      | exact (h1 _).2
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)
      | tauto

theorem rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.heads rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.heads], fun E _ => rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.heads rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.heads], fun E _ => rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
