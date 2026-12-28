module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_05.Lemmas.BinomialFactorReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.Lemmas.ComplexIntegerExponents -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRule005TwoBinomialPowersTimesBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRule006TwoBinomialPowersTimesBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRule007TwoBinomialPowersTimesBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRule012ThreeBinomialPowersExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules001To004WithPowersOfBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules010To011WithPowersOfBinomialByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules014To018OfThreeBinomialPowers -- shake: keep (proof discovery)
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.conditions rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.body rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.result rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_05Rule017ThreeBinomialPowersRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule017ThreeBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨rfl, k1, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := P.pow x n ^ k1) k1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H4 ⊢
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : P.pow x n * c + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d) * (1 / P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp), h, zero_mul])
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * c + d) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (by
      rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : d + c * P.pow x n ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + c * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * c + d) ^ k1) k1
      (hn2)
      (by ring) (by
      rw [show d + c * P.pow x n = (P.pow x n * c + d) by ring, ])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H1, H2⟩, H1, hp4.1⟩, H1, H6⟩, hp2.1, (zpow_ne_zero k1 (L.pow_ne H1))⟩, ?_⟩
  ring

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_real : rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_complex : rubi01_01_03_05Rule017ThreeBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_05Rule017ThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.conditions rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.body rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.result rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_05Rule018ThreeBinomialPowersRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule018ThreeBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨rfl, ⟨k1, rfl⟩, k2, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : P.pow x n ^ (k1 + k2) = P.pow x n ^ k1 * P.pow x n ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n :=
      k2) (L.pow_ne H1) 1 1 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * ((k1 : 𝕜) + (k2 : 𝕜))) (r :=
      P.pow x n ^ k1 * P.pow x n ^ k2) (k1 + k2) 0 H1 rfl
      (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H4 ⊢
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H2)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hn2 : P.pow x n * f + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := e + f * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n * f + e) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by ring) (by
      rw [show e + f * P.pow x n = (P.pow x n * f + e) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn3 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n * b + a)) / (P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H1))
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hn4 : f + e * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show f + e * (P.pow x n)⁻¹ = ((P.pow x n * f + e)) / (P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn2) ((L.pow_ne H1))
  have hz3 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + e * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r :=
      (P.pow x n * f + e) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn4)
      (by ring) (by
      rw [show f + e * (P.pow x n)⁻¹ = (P.pow x n * f + e) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k2 = -k2 by ring, hz3])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H4⟩, hp1.1, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H1))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H1))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize X1 ^ k2 = X3 at *
  generalize P.pow (c + d * X1⁻¹) q = X4 at *
  generalize (X1 * b + a) ^ k1 = X5 at *
  generalize (X1 * f + e) ^ k2 = X6 at *
  field_simp

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_real : rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_complex : rubi01_01_03_05Rule018ThreeBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_05Rule018ThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
