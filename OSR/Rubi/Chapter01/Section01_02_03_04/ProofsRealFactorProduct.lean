module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Real products and quotients of already-defined powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The two source powers give all real domain information for their product. -/
def rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingOnTheSourceDomain : CalculusRule :=
  { rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingOnTheSourceDomain"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:115"
    conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int (0))] }

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingOnTheSourceDomain_holds_real :
    rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingOnTheSourceDomain.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingOnTheSourceDomain, rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, real_pow_eq, real_pow_defined_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1,
    env "d2" = d2, env "e2" = e2, env "f" = f, env "m" = m, env "p" = p, env "q" = q,
    env "n" = n, env "n2" = n2, env "non2" = non2 at *
  obtain ⟨rfl, ⟨_, rfl⟩, hcross⟩ := hc
  obtain ⟨⟨⟨hX, hNhalf, hU⟩, _, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
  have h := (rpow_mul_of_defined hNhalf 2).2
  norm_num only [Int.cast_ofNat, zpow_ofNat] at h
  rw [one_div] at h
  rw [show 2 * (n * 2⁻¹) = n by ring] at h
  have factor : d1 * d2 + e1 * e2 * x ^ n =
      (d1 + e1 * x ^ (n * 2⁻¹)) * (d2 + e2 * x ^ (n * 2⁻¹)) := by
    rw [h]
    linear_combination -x ^ (n * 2⁻¹) * hcross
  have hmul := RealRule.mul_rpow hU hV
  rw [factor]
  refine ⟨⟨⟨hX, hN, hmul.1⟩, ⟨hN, hN2⟩, hQ⟩, ?_⟩
  rw [hmul.2]
  ring

/-- If `p` is not integral, the source must force the shared factor positive. -/
private theorem real_factor_quotient {u v p q : ℝ}
    (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, q = k)
    (huv : 0 < u * v ∨ u * v ≠ 0 ∧ ∃ k : ℤ, p = k)
    (h : (∃ k : ℤ, p = k) ∨ ¬ (∃ k : ℤ, q = k)) :
    (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, q + p = k) ∧
      (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, p = k) ∧
      u ^ (q + p) * v ^ p = u ^ q * (u * v) ^ p := by
  have hv0 := right_ne_zero_of_mul (ne_zero_of_rpow_defined huv)
  have hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, p = k := by
    rcases h with hp | hq
    · exact .inr ⟨hv0, hp⟩
    · rcases huv with hp | hp
      · exact .inl ((pos_iff_pos_of_mul_pos hp).1 (RealRule.pos_of_not_int hq hu))
      · exact .inr ⟨hv0, hp.2⟩
  have hup : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := h.elim
    (fun hp => .inr ⟨ne_zero_of_rpow_defined hu, hp⟩)
    (fun hq => .inl (RealRule.pos_of_not_int hq hu))
  have hadd := rpow_add_of_defined hu hup
  exact ⟨hadd.1, hv, by rw [hadd.2, (RealRule.mul_rpow hup hv).2, mul_assoc]⟩

/-- Keep the written divisors and allow nonintegral orders when the source forces positivity. -/
def rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtDefinedFactorOrders : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtDefinedFactorOrders"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:17"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0),
      .or (.int (.var "p")) (.nint (.var "q"))] }

theorem rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtDefinedFactorOrders_holds_real :
    rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtDefinedFactorOrders.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtDefinedFactorOrders, rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, real_pow_eq, real_pow_defined_iff, intValue?_eq_some_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨rfl, hrel, hd, he, horders⟩ := hc
  obtain ⟨⟨hX, hN, hU⟩, hN2, hQ⟩ := hF
  have hsquare := (rpow_mul_of_defined hN 2).2
  norm_num only [Int.cast_ofNat, zpow_ofNat] at hsquare
  have hfactor : a + b * x ^ n + c * x ^ (2 * n) =
      (d + e * x ^ n) * (a * d⁻¹ + (c * e⁻¹) * x ^ n) := by
    rw [hsquare]
    field_simp
    linear_combination -x ^ n * hrel
  rw [hfactor] at hQ ⊢
  obtain ⟨hS, hV, hval⟩ := real_factor_quotient hU hQ horders
  refine ⟨⟨⟨hX, hN, hS⟩, ⟨hd, he, hN⟩, hV⟩, ?_⟩
  rw [mul_assoc, hval, ← mul_assoc]

/-- Keep the written divisors and allow nonintegral orders when the source forces positivity. -/
def rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingAtDefinedFactorOrders : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingAtDefinedFactorOrders"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0),
      .or (.int (.var "p")) (.nint (.var "q"))] }

theorem rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingAtDefinedFactorOrders_holds_real :
    rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingAtDefinedFactorOrders.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingAtDefinedFactorOrders, rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, real_pow_eq, real_pow_defined_iff, intValue?_eq_some_iff] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨rfl, hrel, hd, he, horders⟩ := hc
  obtain ⟨⟨hX, hN, hU⟩, hN2, hQ⟩ := hF
  have hsquare := (rpow_mul_of_defined hN 2).2
  norm_num only [Int.cast_ofNat, zpow_ofNat] at hsquare
  have hfactor : a + c * x ^ (2 * n) =
      (d + e * x ^ n) * (a * d⁻¹ + (c * e⁻¹) * x ^ n) := by
    rw [hsquare]
    field_simp
    linear_combination -x ^ n * hrel
  rw [hfactor] at hQ ⊢
  obtain ⟨hS, hV, hval⟩ := real_factor_quotient hU hQ horders
  refine ⟨⟨⟨hX, hN, hS⟩, ⟨hd, he, hN⟩, hV⟩, ?_⟩
  rw [mul_assoc, hval, ← mul_assoc]

end OSR.Rubi
