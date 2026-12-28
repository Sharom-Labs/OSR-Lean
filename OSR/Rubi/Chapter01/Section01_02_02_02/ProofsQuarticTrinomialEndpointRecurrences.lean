module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule025XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (proof discovery)
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsReleaseQuarticReductionsWithWrittenDivisors
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Quartic trinomial recurrences on the domain of the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The remaining scalar denominators are exactly those written in the result. -/
def rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors : CalculusRule := { rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:20"
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_real : rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_real

theorem rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_complex : rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex

/-- The remaining scalar denominators are exactly those written in the result. -/
def rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors : CalculusRule := { rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:15"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.conditions rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.body rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.result
        rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors, rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H6, H2⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + -1 * 3) (r := P.pow (d * x) m * ((d
      * x) ^ 3)⁻¹) 1 (-3) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b
      * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + -1 * 3 + -1) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2 + c
      * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c
      * x ^ 4) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d * x) (e := m + -1 * 4) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H6) (H2)⟩, mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hd := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize P.pow (d * x) m = X2 at *
  generalize eD1 : m + 4 * p + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_real : rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_complex : rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Version4_16Rule015XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The remaining scalar denominators are exactly those written in the result. -/
def rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors : CalculusRule := { rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:16"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.conditions rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.body rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.result rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors, rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H3, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hn2 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * d ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * d ^ 2 * (m + 1) = a * (m + 1) * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize P.pow (d * x) m = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_real : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_complex : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
