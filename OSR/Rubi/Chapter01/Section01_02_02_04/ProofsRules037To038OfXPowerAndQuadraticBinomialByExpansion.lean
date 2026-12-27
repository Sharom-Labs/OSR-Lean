module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules037To048OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 1.2.2.4 #85: factoring the quartic over `ℝ`. -/
theorem rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.conditions
    rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.body rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.result
      rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.integrals
  intro env hcs t hF
  simp [rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h0, h1⟩ := hF
  obtain ⟨hE, he, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have e0 : e ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id he
  have c0 : c ≠ 0 := by
    rintro rfl
    have h : a = 0 := by
      have : a * e ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 e0)
    exact hQ.self_of_nhds (by rw [h]; ring)
  have hr : 0 ≤ 2 * c ^ 2 * d * e⁻¹ := by
    have h := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg c)) hl.le
    linarith
  have q2 := Real.sq_sqrt hr
  generalize √(2 * c ^ 2 * d * e⁻¹) = q at *
  have hf : ∀ x : ℝ, c * (a + c * x ^ 4) = (c * d * e⁻¹ + -(q * x) + c * x ^ 2) *
    (c * d * e⁻¹ + q * x + c * x ^ 2) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (x ^ 2) * q2
  have hAB : ∀ᶠ x in 𝓝 t, c * d * e⁻¹ + -(q * x) + c * x ^ 2 ≠ 0 ∧ c * d * e⁻¹ + q * x + c * x ^ 2
    ≠ 0 := by
    filter_upwards [hQ] with x h
    exact mul_ne_zero_iff.1 (by rw [← hf]; exact mul_ne_zero c0 h)
  refine ⟨⟨⟨h0, ⟨Or.inl e0, hr⟩, hAB.mono fun x h => Or.inl h.1⟩, h0, ⟨Or.inl e0, hr⟩,
    hAB.mono fun x h => Or.inl h.2⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hAB.self_of_nhds
  have hi : (a + c * t ^ 4)⁻¹ = c * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) *
    (c * d * e⁻¹ + q * t + c * t ^ 2))⁻¹ := by
    rw [← hf]
    have := hQ.self_of_nhds
    field_simp
  rw [hi]
  have hk : d + e * t ^ 2 = e * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) +
    (c * d * e⁻¹ + q * t + c * t ^ 2)) / (2 * c) := by
    field_simp
    ring
  rw [hk]
  generalize c * d * e⁻¹ + -(q * t) + c * t ^ 2 = A at *
  generalize c * d * e⁻¹ + q * t + c * t ^ 2 = B at *
  generalize PowerExtension.real.pow (f * t) m = W at *
  field_simp
  ring

theorem rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.conditions rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.body rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.result rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * e⁻¹ * (2 * c * d + -1 * b * e)) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have he0 : e ≠ 0 := by tauto
  have hE : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by tauto
  have hx : P.powDefined (f * x) m := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (c * e⁻¹ * (2 * c * d + -1 * b * e)) 2 = q at *
  obtain ⟨y, rfl⟩ : ∃ y, d = y * e := ⟨d * e⁻¹, by field_simp⟩
  have hs2 : q ^ 2 = c * (2 * c * y - b) := by rw [hs1]; field_simp; ring
  have hE2 : a = c * y ^ 2 := by
    have h2 : e ^ 2 * (a - c * y ^ 2) = 0 := by linear_combination -hE
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 he0))
  have hy : y * e * e⁻¹ = y := by field_simp
  have hy1 : c * (y * e) * e⁻¹ = c * y := by field_simp
  simp only [hy, hy1] at hF ⊢
  have hf : c * (a + b * x ^ 2 + c * x ^ 4) = (c * y + -1 * q * x + c * x ^ 2) * (c * y + q * x + c * x ^ 2) := by
    rw [hE2]
    linear_combination x ^ 2 * hs2
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hT)
  have hv' : a + b * x ^ 2 + c * x ^ 4 = c⁻¹ * ((c * y + -1 * q * x + c * x ^ 2) * (c * y + q * x + c * x ^ 2)) := by rw [← hf]; field_simp
  have h2c := mul_ne_zero two_ne_zero hc0
  refine ⟨by tauto, ?_⟩
  rw [hv']
  clear hc hv hF hf hv' hs1 hs2 h1 hT hE hE2 hy hy1 h2c
  generalize e1 : c * y + -1 * q * x + c * x ^ 2 = D1 at *
  generalize e2 : c * y + q * x + c * x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
