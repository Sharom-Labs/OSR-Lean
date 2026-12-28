module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules032To041AndVersion4_16Rule006OfXPower

@[expose] public section

/-! # Weighted trinomial reduction at arbitrary outer order -/

noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence retains only the exponent balance and its written divisors. -/
def rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:24"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0), .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.body rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H4, H6, hn2⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  generalize hQ : a + b * P.pow x n + c * P.pow x n ^ 2 = Q at H12 ⊢
  have hQ0 := L.pow.ne_zero _ _ H12
  have hp7 := L.shift (v := Q) (e := p + 1) (r := P.pow Q p * Q) 1 1 H12 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := Q) (e := p + 1 + -1) (r := P.pow Q p) 1 0 H12 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : a * d * n * ((p + 1)) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * d * n * ((p + 1)) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * d * n
        * (p + 1) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2))
        (H6)) (hn2)) (hn3)
  have hn5 : a * n * ((p + 1)) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * n * ((p + 1)) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * n * (p + 1) * (4
        * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)) (hn2)) (hn3)
  refine ⟨⟨⟨H9, ⟨H10, hp1.1⟩, hp7.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10⟩, ⟨H10, hp1.1⟩, hp7.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn7 : (p + 1) ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow Q p = X3 at *
  generalize eD2 : (p + 1) = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst Q eD2 eD3
  ring

theorem rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined instance with a negative monomial order and zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "p" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi
