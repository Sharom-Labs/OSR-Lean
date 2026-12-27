module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Affine powers with a quadratic factor: keep the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- This recurrence needs only the written denominator factors. -/
def rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:69"
    conditions := [.ne (.var "e") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H2, hm⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H7⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]

/-- This recurrence needs only the written denominator factors. -/
def rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:75"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body
        rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H7, hm⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d
        * e + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]

/-- This recurrence needs only the written denominator factors. -/
def rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:105"
    conditions := [.ne (.var "e") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.result
        rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H5, hm⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H10⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]

/-- This recurrence needs only the written denominator factors. -/
def rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:106"
    conditions := [.ne (.var "e") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result
        rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H4, hm⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p
      * (a + c * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := hm
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H9⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]

end OSR.Rubi
