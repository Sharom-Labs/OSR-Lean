module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
import OSR.Toolkit.Algebraic
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi §1.4.1: combining powers of real binomials -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_power_of_product {u v q : ℝ}
    (hu : PowerExtension.real.powDefined u q) (hv : PowerExtension.real.powDefined v q) :
    PowerExtension.real.powDefined (u * v) q ∧ (u * v) ^ q = u ^ q * v ^ q := by
  by_cases hq : ∃ k : ℤ, q = k
  · obtain ⟨k, rfl⟩ := hq
    exact ⟨PowerDerivativeLaws.real.int_defined _ k
      (mul_ne_zero (PowerDerivativeLaws.real.ne_zero _ _ hu) (PowerDerivativeLaws.real.ne_zero _ _ hv)),
      by simp [Real.rpow_intCast, mul_zpow]⟩
  · have hu' := hu.resolve_right fun h => hq h.2
    have hv' := hv.resolve_right fun h => hq h.2
    exact ⟨.inl (mul_pos hu' hv'), Real.mul_rpow hu'.le hv'.le⟩

private theorem real_power_of_positive_ratio {u v q : ℝ}
    (hu : PowerExtension.real.powDefined u q) (hv : PowerExtension.real.powDefined v q) :
    PowerExtension.real.powDefined (v / u) q := by
  by_cases hq : ∃ k : ℤ, q = k
  · obtain ⟨k, rfl⟩ := hq
    exact PowerDerivativeLaws.real.int_defined _ k
      (div_ne_zero (PowerDerivativeLaws.real.ne_zero _ _ hv) (PowerDerivativeLaws.real.ne_zero _ _ hu))
  · exact .inl (div_pos (hv.resolve_right fun h => hq h.2) (hu.resolve_right fun h => hq h.2))

/-- Combine the two real binomial powers using only the coefficient relation and the written divisor. -/
def rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers : CalculusRule := { rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers_holds_real : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zpow_neg_one, zpow_ofNat, OfNat.ofNat_ne_zero, and_self] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "p" = p, env "q" = q, env "u" = u at *
  obtain ⟨hrel, hb⟩ := hc
  obtain ⟨⟨⟨hx, ha⟩, -, hc⟩, hp⟩ := hF
  generalize hy : PowerExtension.real.pow x n = y at ha hc hp ⊢
  have heq : c + d * y = d * b⁻¹ * (a + b * y) := by
    field_simp
    linear_combination hrel
  have hs : PowerExtension.real.powDefined (d * b⁻¹) q := by
    have hA := PowerDerivativeLaws.real.ne_zero _ _ ha
    have he : (c + d * y) / (a + b * y) = d * b⁻¹ := by rw [heq, mul_div_cancel_right₀ _ hA]
    rw [← he]
    exact real_power_of_positive_ratio ha hc
  have hmul := (real_power_of_product hs ha).2
  have hdup := InterpretationLaws.real.alg.add (a + b * y) q q ha ha
  rw [←two_mul] at hdup
  change PowerExtension.real.pow (d * b⁻¹ * (a + b*y)) q =
    PowerExtension.real.pow (d * b⁻¹) q * PowerExtension.real.pow (a + b*y) q at hmul
  have hinner : e * PowerExtension.real.pow (d * b⁻¹) q * PowerExtension.real.pow (a + b*y) (2*q) =
      e * PowerExtension.real.pow (a + b*y) q * PowerExtension.real.pow (c + d*y) q := by
    rw [heq, hmul, hdup.2]
    ring
  exact ⟨⟨⟨⟨hb, hs⟩, hx, hdup.1⟩, (by rwa [hinner])⟩, by rw [hinner]⟩

/-- Combine the two real binomial powers using only the coefficient relation and the written divisor. -/
def rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers : CalculusRule := { rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers_holds_real : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingForRealPowers, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zpow_neg_one, zpow_ofNat, OfNat.ofNat_ne_zero, and_self] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "p" = p, env "q" = q, env "u" = u at *
  obtain ⟨hrel, hb⟩ := hc
  obtain ⟨⟨⟨hx, ha⟩, -, hc⟩, hp⟩ := hF
  have hx2 := Toolkit.pow_two_mul_eq_sq Toolkit.real_pow_add_mul_intCast hx
  rw [hx2.2]
  generalize hy : PowerExtension.real.pow x n = y at ha hc hp ⊢
  have heq : -1 * a ^ 2 * d * b⁻¹ + b * d * y ^ 2 = (a + b * y) * (c + d * y) := by
    field_simp
    linear_combination (-a - b*y) * hrel
  obtain ⟨hd, hmul⟩ := real_power_of_product ha hc
  change PowerExtension.real.pow ((a + b*y) * (c + d*y)) q =
    PowerExtension.real.pow (a + b*y) q * PowerExtension.real.pow (c + d*y) q at hmul
  simp only [false_implies, true_and, heq, hmul, ← mul_assoc e]
  exact ⟨⟨⟨⟨hb, hx2.1⟩, hd⟩, hp⟩, trivial⟩

/-- Combine the two real powers using the opposite-linear coefficient identity. -/
def rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingForRealPowers : CalculusRule := { rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingForRealPowers"
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))] }

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingForRealPowers_holds_real : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingForRealPowers.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingForRealPowers, rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" = q, env "u" = u, env
    "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2 at *
  simp only [PowerDerivativeLaws.real.pow_neg_one] at *
  obtain ⟨hh, hrel⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, hN, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : ℝ) (hx : PowerExtension.real.powDefined x non2) : a1 * a2 + b1 * b2 * PowerExtension.real.pow x n =
      (a1 + b1 * PowerExtension.real.pow x non2) * (a2 + b2 * PowerExtension.real.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq Toolkit.real_pow_add_mul_intCast hx).2]
    linear_combination -PowerExtension.real.pow x non2 * hrel
  have hp (x : ℝ) := real_power_of_product (u := a1 + b1 * PowerExtension.real.pow x non2)
    (v := a2 + b2 * PowerExtension.real.pow x non2) (q := p)
  have hQ : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (a1 * a2 + b1 * b2 * PowerExtension.real.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds]
  have he := (hp t hA.self_of_nhds hB.self_of_nhds).2
  change PowerExtension.real.pow _ _ = PowerExtension.real.pow _ _ * PowerExtension.real.pow _ _ at he
  rw [he]
  ring

/-- Combine the two real powers using the opposite-linear coefficient identity. -/
def rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingForRealPowers : CalculusRule := { rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingForRealPowers"
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))] }

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingForRealPowers_holds_real : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingForRealPowers.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingForRealPowers, rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q, env
    "u" = u, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2, env
    "n2" = n2 at *
  simp only [PowerDerivativeLaws.real.pow_neg_one] at *
  obtain ⟨hh, rfl, hrel⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, ⟨hN, hN2⟩, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : ℝ) (hx : PowerExtension.real.powDefined x non2) : a1 * a2 + b1 * b2 * PowerExtension.real.pow x n =
      (a1 + b1 * PowerExtension.real.pow x non2) * (a2 + b2 * PowerExtension.real.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq Toolkit.real_pow_add_mul_intCast hx).2]
    linear_combination -PowerExtension.real.pow x non2 * hrel
  have hp (x : ℝ) := real_power_of_product (u := a1 + b1 * PowerExtension.real.pow x non2)
    (v := a2 + b2 * PowerExtension.real.pow x non2) (q := p)
  have hQ : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (a1 * a2 + b1 * b2 * PowerExtension.real.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds]
  have he := (hp t hA.self_of_nhds hB.self_of_nhds).2
  change PowerExtension.real.pow _ _ = PowerExtension.real.pow _ _ * PowerExtension.real.pow _ _ at he
  rw [he]
  ring

/-- Combine the two real powers using the opposite-linear coefficient identity. -/
def rubi01_04_01Rule046FourBinomialPowersRewritingForRealPowers : CalculusRule := { rubi01_04_01Rule046FourBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule046FourBinomialPowersRewritingForRealPowers"
  conditions := [.eq (.var "n2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "e2") (.var "f1")) (.app2 .mul (.var "e1") (.var "f2"))) (.int (0))] }

theorem rubi01_04_01Rule046FourBinomialPowersRewritingForRealPowers_holds_real : rubi01_04_01Rule046FourBinomialPowersRewritingForRealPowers.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_04_01Rule046FourBinomialPowersRewritingForRealPowers, rubi01_04_01Rule046FourBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r, env "e1" = e1, env "f1" = f1, env "e2" = e2, env "f2" = f2, env "n2" = n2
    at *
  simp only [PowerDerivativeLaws.real.pow_neg_one] at *
  obtain ⟨hh, hrel⟩ := hcs
  obtain ⟨⟨⟨⟨hN, hP⟩, -, hC⟩, hH, hA⟩, -, hB⟩ := hF
  have h2n : 2 * n2 = n := by rw [hh]; field_simp
  have hs (x : ℝ) (hx : PowerExtension.real.powDefined x n2) : e1 * e2 + f1 * f2 * PowerExtension.real.pow x n =
      (e1 + f1 * PowerExtension.real.pow x n2) * (e2 + f2 * PowerExtension.real.pow x n2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq Toolkit.real_pow_add_mul_intCast hx).2]
    linear_combination -PowerExtension.real.pow x n2 * hrel
  have hp (x : ℝ) := real_power_of_product (u := e1 + f1 * PowerExtension.real.pow x n2)
    (v := e2 + f2 * PowerExtension.real.pow x n2) (q := r)
  have hQ : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (e1 * e2 + f1 * f2 * PowerExtension.real.pow x n) r :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds]
  have he := (hp t hA.self_of_nhds hB.self_of_nhds).2
  change PowerExtension.real.pow _ _ = PowerExtension.real.pow _ _ * PowerExtension.real.pow _ _ at he
  rw [he]
  ring

end OSR.Rubi
