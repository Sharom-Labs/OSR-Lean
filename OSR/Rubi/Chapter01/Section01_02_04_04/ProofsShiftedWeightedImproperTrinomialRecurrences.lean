module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_04.StatedRules001To018
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Weighted trinomial recurrences with their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The weighted recurrence with the exponent balance and nonzero written divisors. -/
def rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:13"
    conditions := [.eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
      .int (.app2 .add (.var "q") (.var "r")),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.var "p"))) (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)] }

private theorem rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, H2⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H13 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz1
  have hp7 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H13 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (-r + (k1 : 𝕜))) (r := P.pow x m * (P.pow x r)⁻¹
      * x ^ k1) 1 (-1) k1 H12 H13
      rfl (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H16 ⊢
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + -1 * 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  have hn1 : m + p * r + p * (k1 : 𝕜) + r + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : m + p * r + p * (k1 : 𝕜) + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn3 : (m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1) * (m + p
      * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2 * p + 1) + 1) ≠ 0 := by
    rw [show (m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1) * (m + p
        * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
        * p + 1) + 1) = (m + p * r + p * (k1 : 𝕜) + r + 1) * (m + p * r + p * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp9.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H16⟩, hn3⟩,
      hn3⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H13)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H16)
  have hn4 : m + p * (2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : a * (X2⁻¹ * X3) + c * (X2 * X3) = D1 at *
  generalize eD2 : m + p * (2 * (-r + (k1 : 𝕜) + r) + -1 * (-r + (k1 : 𝕜))) + 1 = D2 at *
  generalize eD3 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_04Rule007XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The weighted recurrence with the exponent balance and nonzero written divisors. -/
def rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:6"
    conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
      .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .int (.var "n"),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
      .ne (.var "c") (.int 0)] }

private theorem rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "b" = b, env "n" = n, env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, H2, H10⟩ := hc
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H14 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb2 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H14 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb3 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H12 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-k1) = (x ^ k1)⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H12 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp8 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H14 rfl
      (by push_cast; ring) (by rw [hb5]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * (k1 : 𝕜) + q) (r := P.pow x m * P.pow x q
      * (x ^ k1)⁻¹) 1 1 (-k1) H12 H14
      rfl (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H17 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H17 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨⟨H14, hp2.1⟩, hp3.1⟩, H17⟩, ⟨⟨⟨hp4.1, ⟨⟨H14, hp2.1⟩, hp3.1⟩, hp10.1⟩,
      mul_ne_zero (H10) (H2)⟩, mul_ne_zero (H10) (H2)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H14)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_04Rule010XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The weighted recurrence with the exponent balance and nonzero written divisors. -/
def rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:15"
    conditions := [.eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
      .int (.app2 .add (.var "q") (.var "r")),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
      .ne (.var "c") (.int 0)] }

private theorem rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "r" = r, env "a" = a, env "q" = q,
      env "c" = c, env "j" = j, env "p" = p at *
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, H8⟩ := hc
  obtain rfl : q = -r + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hb1 : x ^ k1 = x ^ k1 := rfl
  have hp1 := L.shift (v := x) (e := -r + (k1 : 𝕜)) (r := (P.pow x r)⁻¹ * x ^ k1) (-1) k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r * x ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp3 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1) (r := P.pow x m
      * ((x ^ k1)⁻¹ * x)) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp4 := L.shift (v := x) (e := m + -1 * (-r + (k1 : 𝕜) + r) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := -r + (k1 : 𝕜) + -1) (r := (P.pow x r)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := 2 * (-r + (k1 : 𝕜) + r) + -1
      * (-r + (k1 : 𝕜)) + -1) (r := P.pow x r * (x ^ k1 * x⁻¹)) 1 (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1
      * (-r + (k1 : 𝕜) + r) + (-r + (k1 : 𝕜))) (r := P.pow x m * (P.pow x r)⁻¹) 1 (-1) 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := x) (e := -r + (k1 : 𝕜) + r + -1
      * (-r + (k1 : 𝕜))) (r := P.pow x r) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H14 ⊢
  have hp9 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p * (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r * x ^ k1))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) (e := p + 1 + -1) (r := P.pow (a * ((P.pow x r)⁻¹ * x ^ k1) + c * (P.pow x r
      * x ^ k1)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨⟨hp7.1, hp8.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp9.1⟩,
      mul_ne_zero (H8) (H1)⟩, mul_ne_zero (H8) (H1)⟩, ?_⟩
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H11)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * (X2⁻¹ * X3) + c * (X2 * X3)) p = X4 at *
  generalize eD1 : m + p * (-r + (k1 : 𝕜)) + (-r + (k1 : 𝕜) + r + -1 * (-r + (k1 : 𝕜))) * (2
      * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_04Rule011XPowerTimesBinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
