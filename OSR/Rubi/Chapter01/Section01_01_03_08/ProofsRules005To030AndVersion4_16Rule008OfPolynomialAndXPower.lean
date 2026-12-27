module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules005To030AndVersion4_16Rule008
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.QuarticRootPrimitives
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule018XPowerTimesPolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.body rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.result rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨-, hq1, Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(a2 * b1) / b2) ∧ I.lt 0 a2) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(a2 * b1) / b2 + b1 * P.pow x n) (a2 + b2 * P.pow x n) (-(a2
      * b1) / b2) a2 p hc_1 (by field_simp; ring)
  have hs_1 : -(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2 = (-(a2 * b1) / b2 + b1 * P.pow x n)
      * (a2 + b2 * P.pow x n) := by field_simp; ring
  have hp2 : P.powDefined (-(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p ∧ P.pow (-(a2
      * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p = P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p
      * P.pow (a2 + b2 * P.pow x n) p := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H12, H14⟩, hj1.2 (hj1.1.2 ⟨H12, H14⟩)⟩
  simp only [hp2.2]
  refine ⟨⟨⟨H9, H10⟩, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.body rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.result rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hc0, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have r := polynomialQuotient_mul_self_of_constant_coefficient_zero hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, r.1⟩⟩, h4⟩, hc0, ?_⟩
  field_simp
  linear_combination P.pow (d * x) m * P.pow (a + b * P.pow x n) p * r.2

theorem rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Version4_16Rule008XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

open OSR.Toolkit in
private theorem antiderivative_of_x_squared_times_quartic_coefficients {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.conditions rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.body rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.result := by
  intro env hc t hF
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  have pow_four (v : 𝕜) : P.pow v 4 = v ^ 4 := by simpa using L.pow_int (u := v) 4
  have pow_three (v : 𝕜) : P.pow v 3 = v ^ 3 := by simpa using L.pow_int (u := v) 3
  have toInt_neg_one : I.toInt? (-1 : 𝕜) = some (-1) := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_eq_true,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_ofNat, exists_eq_left', Option.some.injEq, exists_const,
    L.pow.pow_neg_one, L.pow.pow_two, pow_four, pow_three, toInt_neg_one, Int.reduceNeg, Int.reduceLT, true_implies] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨_, hpoly⟩, ⟨_, hdegree⟩, ⟨_, h4⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, hrel⟩, ha, hb⟩ := hc
  let q : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "P4" [v], fun v => I.ext.fnDefined "P4" [v]⟩
  have hf : Heads.IsPolynomialFunction q := (hP _ _).1 hpoly
  have hn := natDegree_eq_of_exponent_head_eq hX (f := q) 4 (by simpa only [Nat.cast_ofNat, Heads.polynomialDegree, q] using hdegree)
  have hlt : (Heads.polynomialOfFunction q.val).natDegree < 5 := by rw [hn]; decide
  obtain ⟨hd0, hk0⟩ := coefficient_head_eq_polynomial_coeff hC hf 0 (by norm_num : (0 : 𝕜) = (0 : ℕ))
  obtain ⟨hd1, hk1⟩ := coefficient_head_eq_polynomial_coeff hC hf 1 (by norm_num : (1 : 𝕜) = (1 : ℕ))
  obtain ⟨hd2, hk2⟩ := coefficient_head_eq_polynomial_coeff hC hf 2 (by norm_num : (2 : 𝕜) = (2 : ℕ))
  obtain ⟨hd3, hk3⟩ := coefficient_head_eq_polynomial_coeff hC hf 3 (by norm_num : (3 : 𝕜) = (3 : ℕ))
  obtain ⟨hd4, hk4⟩ := coefficient_head_eq_polynomial_coeff hC hf 4 (by norm_num : (4 : 𝕜) = (4 : ℕ))
  dsimp only [Heads.polynomialCoefficient, q] at hd0 hk0 hd1 hk1 hd2 hk2 hd3 hk3 hd4 hk4
  simp only [hk0, hk1, hk2, hk3, hk4] at h4 h2 h3 hrel ⊢
  have hv := eval_coefficients hf hlt t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one] at hv
  let u := fun v : 𝕜 => a + b * v ^ 4
  have hu : HasDerivAt u (4 * b * t ^ 3) t := by
    unfold u
    convert (((hasDerivAt_id' t).fun_pow 4).const_mul b).const_add a using 1
    ring
  let k0 := (Heads.polynomialOfFunction q.val).coeff 0
  let k1 := (Heads.polynomialOfFunction q.val).coeff 1
  let k2 := (Heads.polynomialOfFunction q.val).coeff 2
  let k3 := (Heads.polynomialOfFunction q.val).coeff 3
  let k4 := (Heads.polynomialOfFunction q.val).coeff 4
  let f := fun v : 𝕜 => -(k1 + -1 * 2 * k4 * v ^ 3)
  have hd : HasDerivAt f (6 * k4 * t ^ 2) t := by
    unfold f
    convert ((((hasDerivAt_id' t).fun_pow 3).const_mul (-1 * 2 * k4)).const_add k1).fun_neg using 1
    ring
  have hk : (2 * b) ≠ 0 := by apply_rules [mul_ne_zero, two_ne_zero]
  have hp {v : 𝕜} (hv : (∃ z, I.toInt? (3 * 2⁻¹ : 𝕜) = some z ∧ (z < 0 → u v ≠ 0)) ∨
      P.powDefined (u v) (3 * 2⁻¹)) : P.powDefined (u v) (3 * 2⁻¹) := by
    refine hv.resolve_left ?_
    rintro ⟨z, hz, -⟩
    have hz' := (I.toInt?_eq _ _).mp hz
    have hi : ((2 * z : ℤ) : 𝕜) = 3 := by push_cast; rw [← hz']; field_simp
    have : (2 * z : ℤ) = 3 := Int.cast_injective (by simpa using hi : ((2 * z : ℤ) : 𝕜) = ((3 : ℤ) : 𝕜))
    omega
  refine ⟨hF.mono fun v hv' => ?_, ?_⟩
  · obtain ⟨hr, hu0, _⟩ := L.pow_three_halves (hp hv'.2.1.2)
    have hs : ∃ v, q.dom v := ⟨t, hF.self_of_nhds.1⟩
    exact ⟨⟨⟨hs, hd1⟩, hs, hd4⟩, hr, Or.inl (mul_ne_zero hk (L.root_ne_zero hr hu0))⟩
  have h := (L.hasDerivAt_div_scaled_root_of_three_halves hd hu (hp hF.self_of_nhds.2.1.2) hk)
  have hfun := h.congr_deriv (show _ = (t ^ 2 * q.val t * (P.pow (u t) (3 * 2⁻¹))⁻¹) by
    have he : (6 * k4 * t ^ 2) * u t - f t * (2⁻¹ * (4 * b * t ^ 3)) = (t ^ 2 * (k0 + k1 * t + k2 * t ^ 2 + k3 * t ^ 3 + k4 * t ^ 4)) * (2 * b) := by
      change k2 = 0 at h2
      change k3 = 0 at h3
      change b * k0 + -1 * 3 * a * k4 = 0 at hrel
      dsimp only [u, f]
      rw [show (2⁻¹ : 𝕜) * (4 * b * t ^ 3) = 2 * b * t ^ 3 by field_simp; ring]
      linear_combination -2 * b * t ^ 4 * h2 - 2 * b * t ^ 5 * h3 - 2 * t ^ 2 * hrel
    change q.val t = _ at hv
    rw [he, hv]
    generalize (P.pow (u t) (3 * 2⁻¹))⁻¹ = r
    generalize (2 * b) = d at hk ⊢
    rw [mul_assoc _ d d⁻¹, mul_inv_cancel₀ hk, mul_one])
  simpa only [f, u, q, k0, k1, k2, k3, k4, neg_one_mul] using hfun


theorem rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_x_squared_times_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_x_squared_times_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)⟩

open OSR.Toolkit in
private theorem binomial_power_integration_by_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.conditions rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.body rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.result rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.integrals := by
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  simp only [rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, L.pow.pow_neg_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "p" = p at *
  obtain ⟨⟨_, hpoly⟩, hm, hlt, _, _, hb, hn⟩ := hc
  obtain ⟨⟨hM, hQ⟩, hP'⟩ := hF
  have he : m = n - 1 := by linear_combination hm
  have hp1 : p + 1 ≠ 0 := by
    intro hh
    have hh' : p = -1 := eq_neg_of_add_eq_zero_left hh
    subst p
    have := LP.lt_intCast (-1) (-1) (by simpa using hlt)
    omega
  have hDen := mul_ne_zero (mul_ne_zero hb hn) hp1
  have hpoly' := (hP _ _).1 hpoly
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD hpoly' t
  dsimp only [Heads.derivative] at hD1
  let u := fun v => a + b * P.pow v n
  have hx := L.pow.ne_zero _ _ hM
  have hN : P.powDefined t n := L.pow.defined_of_eq_add_int 1 hM (by rw [he]; push_cast; ring)
  have du : HasDerivAt u (b * (n * P.pow t m)) t := by
    simpa only [he] using ((L.pow.deriv t n hN).const_mul b).const_add a
  have hShift := L.pow.defined_add_one hP'.2
  have dp := L.pow.hasDerivAt_comp (f := u) hShift du
  rw [add_sub_cancel_right] at dp
  dsimp only [PartialFunction.val] at hD2
  refine ⟨_, (hD2.fun_mul dp).mul_const _, hasDerivAt_const _ _,
    ⟨⟨⟨hQ, hN, hShift⟩, hDen⟩, hDen, ⟨⟨⟨t, hQ⟩, hD1.1⟩, hN, hShift⟩⟩, ?_⟩
  rw [hD1.2]
  generalize I.ext.fn "Pq" [t] = Q, P.pow t m = V, P.pow (u t) p = U, P.pow (u t) (p + 1) = U1
  change (D * U1 + Q * ((p + 1) * U * (b * (n * V)))) * (b * n * (p + 1))⁻¹ +
    -1 * 1 * (b * n * (p + 1))⁻¹ * (D * U1) = V * Q * U
  field_simp
  ring


theorem rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.derivative],
    fun E hE => binomial_power_integration_by_parts (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.derivative],
    fun E hE => binomial_power_integration_by_parts (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

end

end OSR.Rubi
