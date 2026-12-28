module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Binomial recurrences at the leading coefficient -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:46"
    conditions := [.int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

private theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.body rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H5⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (c * x) m * ((c ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H9 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  refine ⟨⟨hp7.1, hp1.1, H9⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, mul_ne_zero (H5) (H1)⟩, hp4.1,
      mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + (k1 : 𝕜) * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "p"] [("c", [([], 1)])]
    (rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex) (by decide)

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-1, by norm_num⟩

/-- The recurrence keeps the domain and the guards for the written divisors, not the selection tests. -/
def rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:47"
    conditions := [.int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_real

theorem rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_03_02Rule057XPowerTimesBinomialPowerReductionWithWrittenDivisors_holds_complex

/-- A defined source outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "m" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_01_03_02Rule058XPowerTimesBinomialPowerReductionWithWrittenDivisors, rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-1, by norm_num⟩

end OSR.Rubi
