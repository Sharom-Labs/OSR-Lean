module

public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRule061ThreeBinomialPowersRewriting
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsVersion4_16Rule012TwoBinomialPowersRewriting
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealArbitraryScaleSplit
import OSR.Toolkit.RealPowerValues

@[expose] public section

/-! # Real binomial factorizations on the source power chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Split the real product power when the written source forces a positive first factor or `p` is integral. -/
def rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerateWithPowerDomainSplit : CalculusRule := { rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate with
  id := "integration.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerateWithPowerDomainSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.nint (.var "q")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerateWithPowerDomainSplit_holds_real : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerateWithPowerDomainSplit.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerateWithPowerDomainSplit, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q,
      env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hbal, horder, hd, he⟩ := hc
  obtain ⟨⟨hN, hL⟩, hN2, hQ⟩ := hF
  simp only [real_pow_defined_iff, real_pow_eq] at *
  have hDouble : x ^ (2 * n) = (x ^ n) ^ 2 := by
    rcases hN with hx | ⟨hx, j, rfl⟩
    · rw [mul_comm, Real.rpow_mul hx.le, Real.rpow_two]
    · rw [← Int.cast_ofNat (R := ℝ) (n := 2), ← Int.cast_mul, Real.rpow_intCast,
        Real.rpow_intCast, mul_comm (2 : ℤ), zpow_mul]
      norm_num
  let B := d + e * x ^ n
  let C := a * d⁻¹ + c * e⁻¹ * x ^ n
  have H : a + c * x ^ (2 * n) = B * C := by
    rw [hDouble]
    dsimp [B, C]
    field_simp
    linear_combination -x ^ n * hbal
  rw [H] at hQ ⊢
  have hw : (∃ j : ℤ, p = j) ∨ 0 < B := horder.imp id (fun hn => hL.resolve_right (fun hy => hn hy.2))
  obtain ⟨hB, hC, hBC⟩ := (real_pow_split_iff (u := B) (v := C) hL hQ).2 hw
  exact ⟨⟨⟨hN, hB⟩, ⟨hd, he, hN⟩, hC⟩, hBC⟩

/-- Split the real product power when the written source forces a positive first factor or `p` is integral. -/
def rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerateWithPowerDomainSplit : CalculusRule := { rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate with
  id := "integration.rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerateWithPowerDomainSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.nint (.var "q")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerateWithPowerDomainSplit_holds_real : rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerateWithPowerDomainSplit.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerateWithPowerDomainSplit, rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q,
      env "f" = f, env "g" = g, env "r" = r,
      env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hbal, horder, hd, he⟩ := hc
  obtain ⟨⟨⟨hN, hL⟩, hNW, hW⟩, hN2, hQ⟩ := hF
  simp only [real_pow_defined_iff, real_pow_eq] at *
  have hDouble : x ^ (2 * n) = (x ^ n) ^ 2 := by
    rcases hN with hx | ⟨hx, j, rfl⟩
    · rw [mul_comm, Real.rpow_mul hx.le, Real.rpow_two]
    · rw [← Int.cast_ofNat (R := ℝ) (n := 2), ← Int.cast_mul, Real.rpow_intCast,
        Real.rpow_intCast, mul_comm (2 : ℤ), zpow_mul]
      norm_num
  let B := d + e * x ^ n
  let C := a * d⁻¹ + c * e⁻¹ * x ^ n
  have H : a + c * x ^ (2 * n) = B * C := by
    rw [hDouble]
    dsimp [B, C]
    field_simp
    linear_combination -x ^ n * hbal
  rw [H] at hQ ⊢
  have hw : (∃ j : ℤ, p = j) ∨ 0 < B := horder.imp id (fun hn => hL.resolve_right (fun hy => hn hy.2))
  obtain ⟨hB, hC, hBC⟩ := (real_pow_split_iff (u := B) (v := C) hL hQ).2 hw
  refine ⟨⟨⟨⟨hN, hB⟩, hNW, hW⟩, ⟨hd, he, hN⟩, hC⟩, ?_⟩
  change B ^ (p + q) * _ * C ^ p = B ^ q * _ * (B * C) ^ p
  rw [mul_right_comm, hBC, mul_right_comm]

private theorem half_not_integer : ¬ ∃ j : ℤ, (1/2 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h : ((2*j : ℤ) : ℝ) = 1 := by push_cast; linarith
  exact (by omega : 2*j ≠ 1) (by exact_mod_cast h)

private noncomputable def splitEnv (a b c : ℝ) (name : String) : ℝ :=
  if name = "p" ∨ name = "q" ∨ name = "m" then 1/2
  else if name = "a" then a else if name = "b" then b else if name = "c" then c
  else if name = "n2" ∨ name = "x" then 2 else 1

/-- The source and residual are defined with `p = 1/2`, outside the old integral-order chart. -/
example :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env := splitEnv (-1) 0 1
    let r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerateWithPowerDomainSplit
    AllConditionsHold I P env r.conditions ∧ TermIsDefined I P env r.body ∧
      AllIntegrandsDefined I P env r.integrals := by
  norm_num [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerateWithPowerDomainSplit, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, splitEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, Real.rpow_one,
    Real.rpow_neg_one, intValue?_eq_some_iff, half_not_integer]

/-- The source and residual are defined with `p = 1/2`, outside the old integral-order chart. -/
example :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env := splitEnv (-1) 0 1
    let r := rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerateWithPowerDomainSplit
    AllConditionsHold I P env r.conditions ∧ TermIsDefined I P env r.body ∧
      AllIntegrandsDefined I P env r.integrals := by
  norm_num [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerateWithPowerDomainSplit, rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, splitEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, Real.rpow_one,
    Real.rpow_neg_one, intValue?_eq_some_iff, half_not_integer]

end OSR.Rubi
