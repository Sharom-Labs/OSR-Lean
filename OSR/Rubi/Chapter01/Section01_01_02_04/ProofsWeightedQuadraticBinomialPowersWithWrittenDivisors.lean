module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Data.String.Basic

@[expose] public noncomputable section

/-! # Quadratic binomial recurrences with exact integer shifts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:6"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] }

private theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.result rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, H1⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) (m)
      * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e
      * x) (m)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b
      * x ^ 2) p * (a + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := p + -1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + -1 * 1) (r := P.pow (c + d * x ^ 2) p
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have H2 : e ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H8, hp5.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (e * x) (m) = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  generalize eD3 : m + 4 * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  linear_combination -2 * p * x ^ 2 * X1 * X2 * X3 * hq1

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "p" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "p" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.result rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, ha, hc, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) (m)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b
      * x ^ 2) p * (a + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := p + 1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e
      * x) (m)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + 1 + -1) (r := P.pow (c + d
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have he : e ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hn3 : 4 * a * c * (p + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hc) hn1
  have hn2 : 4 * a * c * e * (p + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hc) he) hn1
  refine ⟨⟨⟨H7, hp2.1⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) (m) = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  linear_combination (2 * p + 2) * x ^ 2 * X1 * X2 * X3 * hq1

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:23"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.conditions rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.body rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.result rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, H4, H5, hn1⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H8, H9⟩ := hF
  have H2 : e ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hp1 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (e * x) ((-1) * 2
      * p - 3) * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (e * x) ((-1)
      * 2 * p - 3)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : a * b * e * (((-1) * 2 * p - 3) + 1) ≠ 0 := by
    rw [show a * b * e * (((-1) * 2 * p - 3) + 1) = (-2) * a * b * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H2)) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, H5⟩, ?_⟩
  have hn3 : ((-1) * 2 * p - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * p - 3) + 1 = (-2) * (p + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : ((-1) * 2 * p - 3) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "m" then -3 else if k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "m" then -3 else if k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi
