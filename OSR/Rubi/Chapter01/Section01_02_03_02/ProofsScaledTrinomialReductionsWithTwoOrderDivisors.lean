module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule012XPowerTimesTrinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Scaled trinomial power reductions with written divisors -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence without the selection tests on the written orders. -/
def rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m:12"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

private theorem rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.body rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H2, H3, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have H4 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - k1) = (d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz5, hz6]
  have hp6 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz7)
  have hz8 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz8)
  have hp9 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  generalize hQ : a + b * x ^ k1 + c * (x ^ k1) ^ 2 = Q at H12 ⊢
  have hQ0 := L.pow.ne_zero _ _ H12
  have hp11 := L.shift (v := Q) (e := p + -1) (r := P.pow Q p * Q⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := Q) (e := p + -1 * 1) (r := P.pow Q p * Q⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp9.1, ⟨hp1.1, hp2.1⟩, hp12.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H12⟩,
      hp1.1⟩, mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize P.pow Q p = X4 at *
  generalize eD2 : m + 2 * (k1 : 𝕜) * p + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * p + -1 * 1) + 1 = D3 at *
  field_simp
  subst Q eD2 eD3
  ring

theorem rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"] [("d", [([], 1)])]
    (rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex) (by decide)

/-- A defined instance with a negative monomial order and zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "p" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-1, by norm_num⟩

/-- The recurrence without the selection tests on the written orders. -/
def rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopy with
    id := "integration.rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:8"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

private theorem rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.conditions rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.body
        rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.result rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm, rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopy] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H2, H3, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have H4 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - k1) = (d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz5, hz6]
  have hp6 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz7)
  have hz8 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz8)
  have hp9 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  generalize hQ : a + b * x ^ k1 + c * (x ^ k1) ^ 2 = Q at H12 ⊢
  have hQ0 := L.pow.ne_zero _ _ H12
  have hp11 := L.shift (v := Q) (e := p + -1) (r := P.pow Q p * Q⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := Q) (e := p + -1 * 1) (r := P.pow Q p * Q⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp9.1, ⟨hp1.1, hp2.1⟩, hp12.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, H12⟩,
      hp1.1⟩, mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize P.pow Q p = X4 at *
  generalize eD2 : m + 2 * (k1 : 𝕜) * p + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * p + -1 * 1) + 1 = D3 at *
  field_simp
  subst Q eD2 eD3
  ring

theorem rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_real :
    rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_complex :
    rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"] [("d", [([], 1)])]
    (rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.complex) (by decide)

/-- A defined instance with a negative monomial order and zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "p" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopy.conditions := by
  norm_num [rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_03_02Rule012XPowerTimesTrinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-1, by norm_num⟩

end OSR.Rubi
