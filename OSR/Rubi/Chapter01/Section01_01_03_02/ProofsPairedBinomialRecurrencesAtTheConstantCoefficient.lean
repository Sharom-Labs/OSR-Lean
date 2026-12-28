module
public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Paired binomial recurrences at the constant coefficient -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:18"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.result rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, hm⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp5 := L.shift (v := c * x) (e := m + 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m * (c ^ k1
      * x ^ k1)) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1) (r := P.pow (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a1 + b1 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1
      * 1) (r := P.pow (a1 + b1 * P.pow x ((k1 : 𝕜) / 2)) p * (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1
      * 1) (r := P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : c * (m + 1) ≠ 0 := by
    rw [show c * (m + 1) = c * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : c ^ k1 * (m + 1) ≠ 0 := by
    rw [show c ^ k1 * (m + 1) = c ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 H2)) (hn1)
  refine ⟨⟨⟨hp5.1, H9, hp8.1⟩, H9, hp9.1⟩, ⟨⟨⟨⟨hp1.1, H9, H10⟩, H9, H12⟩, hn2⟩, hp2.1, hn3⟩, ?_⟩
  rw [← pow_fraction_pow_denominator L H9 (q := 2) (k := k1) (by push_cast; ring)]
  have hY := L.pow_ne H9
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a1 + b1 * P.pow x ((k1 : 𝕜) / 2) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : a2 + b2 * P.pow x ((k1 : 𝕜) / 2) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a1 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : a1 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  linear_combination (X2 * X5 * X6 * X1 * p * (k1 : 𝕜)) * hq1

theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.conditions := by
  norm_num [rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-2, by norm_num⟩

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction with
    id := "integration.rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:52"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a1") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.result rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, ha, hA, hm⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp5 := L.shift (v := c * x) (e := m + 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m * (c ^ k1
      * x ^ k1)) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (a1 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a1 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : a1 * a2 * c * (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hA) H1) hm
  have hn3 : a1 * a2 * c ^ k1 * (m + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hA) (zpow_ne_zero k1 H1)) hm
  refine ⟨⟨⟨hp5.1, H9, H10⟩, H9, H12⟩, ⟨⟨⟨⟨hp1.1, H9, hp6.1⟩, H9, hp7.1⟩, hn2⟩, hp2.1, hn3⟩, ?_⟩
  rw [← pow_fraction_pow_denominator L H9 (q := 2) (k := k1) (by push_cast; ring)]
  have hY := L.pow_ne H9
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a1 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (X2 * X5 * X6 * X1 * (2 * m + p * (k1 : 𝕜) + (k1 : 𝕜) + 2)) * hq1

theorem rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.conditions := by
  norm_num [rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-2, by norm_num⟩

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate with
    id := "integration.rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:53"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a1") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors_holds_real : rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_real

theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReductionWithWrittenDivisors_holds_complex

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0
      else if key = "a1" ∨ key = "a2" then 2 else if key = "b1" then -1 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate.conditions := by
  norm_num [rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerateWithWrittenDivisors, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-2, by norm_num⟩

end OSR.Rubi
