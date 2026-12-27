module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi §1.4.1: extracting integer powers from inverse binomials -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Combine powers of binomials related by inversion of their common monomial. -/
def rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards : CalculusRule := { rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards"
  conditions := [.eq (.var "q") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "d")))) (.int 0),
    .ne (.var "a") (.int 0)] }

theorem rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards.conditions rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards.body rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards.result rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards, rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "c" = c,
      env "d" = d, env "q" = q, env "p" = p at *
  obtain ⟨rfl, ⟨k, rfl⟩, hrel, ha⟩ := hc
  obtain ⟨⟨hx, hm⟩, _, hp⟩ := hF
  have hxi := L.shift (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 hx rfl
    (by push_cast; ring) (by simp)
  have hxk := L.shift (e := n * (k : 𝕜)) (r := P.pow x n ^ k) k 0 hx rfl
    (by push_cast; ring) (by simp)
  rw [hxi.2] at hp ⊢
  generalize hy : P.pow x n = y at hm hp hxk ⊢
  have hy₀ : y ≠ 0 := hy ▸ L.pow_ne hx
  have heq : c + d * y⁻¹ = (d * a⁻¹) * (a + b * y) * y⁻¹ := by
    field_simp
    linear_combination (norm := ring) y * hrel
  have hc₀ := L.pow.ne_zero _ _ hp
  have hd₀ : d * a⁻¹ ≠ 0 := by
    intro hz
    apply hc₀
    rw [heq, hz, zero_mul, zero_mul]
  have hscale := L.pow.int_defined _ k hd₀
  have hmk := L.shift (e := m + (k : 𝕜)) (r := P.pow (a + b * y) m * (a + b * y)^k)
    1 k hm rfl (by push_cast; ring) (by simp)
  refine ⟨⟨⟨hx, hmk.1⟩, hxk.1, hxk.2 ▸ zpow_ne_zero k hy₀⟩, ⟨ha, hscale⟩, ?_⟩
  rw [hxk.2, hmk.2, L.pow.pow_int, heq]
  simp only [L.pow.pow_int, mul_zpow, inv_zpow]
  ring


theorem rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards_holds_real : rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards.HoldsForAllExponents .real := rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards_holds_complex : rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingWithInversePowerGuards_holds_of_laws InterpretationLaws.complex

/-- Reverse the binomial at any monomial order when the outer power is integral. -/
def rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower : CalculusRule := { rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower"
  conditions := [.int (.var "p")] }


theorem rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower.conditions rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower.body rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower.result rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower, rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "Fx" = Fx at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n * (k1 : 𝕜)) (r := P.pow x m
      * P.pow x n ^ k1) 1 k1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  have hn2 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n
        * b + a)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize (X2 * b + a) ^ k1 = X4 at *
  field_simp

theorem rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower_holds_real : rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower.HoldsForAllExponents .real := rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower_holds_complex : rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingWithIntegerOuterPower_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
