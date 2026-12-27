module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Split rational factors by shifting the orders of already defined powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A shift uses no new branch choice. -/
private theorem quotient_shift [CharZero 𝕜] (L : InterpretationLaws I P) {u m s r : 𝕜}
    (h : P.powDefined u m) (j : ℤ) (hs : s = m + j) (hr : r = P.pow u m * u ^ j) :
    P.powDefined u s ∧ P.pow u s = r :=
  L.shift 1 j h rfl (by simpa using hs) (by simpa using hr.symm)

/-- Split the rational factor without testing the orders of the powers. -/
def rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion with
    id := "integration.rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:155"
    conditions := [.ne (.var "d") (.int 0)] }

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.body rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.result rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  obtain ⟨⟨hX, hQ⟩, hC⟩ := hF
  have s1 := quotient_shift L (s := m + -1 * 1) (r := P.pow (x) m * (x)⁻¹)
    hX (-1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [s1.2]
  refine ⟨⟨⟨s1.1, hQ⟩, ⟨s1.1, hQ⟩, hC⟩, ⟨hc, hc⟩, ?_⟩
  have hC0 := hC
  have hXv := L.pow.ne_zero _ _ hX
  generalize P.pow (x) m = Xv
  generalize P.pow (a+b*x^2) p = Qw
  generalize hz0 : c+d*x = z0 at hC0 ⊢
  field_simp
  subst z0
  ring

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then -1/3 else if k = "p" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then -1/3 else if k = "p" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionWithDenominatorConditions, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Split the rational factor without testing the orders of the powers. -/
def rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion with
    id := "integration.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:94"
    conditions := [.ne (.var "c") (.int 0)] }

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.body rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.result rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨⟨hC, hQ⟩, hX⟩ := hF
  have s1 := quotient_shift L (s := n + 1) (r := P.pow (c+d*x) n * (c+d*x))
    hC (1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  have s2 := quotient_shift L (s := p + -1 * 1) (r := P.pow (a+b*x^2) p * (a+b*x^2)⁻¹)
    hQ (-1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [s1.2, s2.2]
  refine ⟨⟨⟨⟨s1.1, s2.1⟩, hX⟩, hC, s2.1⟩, ⟨hc, hc⟩, ?_⟩
  have hx := hX
  have hQv := L.pow.ne_zero _ _ hQ
  generalize P.pow (a+b*x^2) p = Qv
  generalize P.pow (c+d*x) n = Cv
  generalize hz0 : a+b*x^2 = z0 at hQv ⊢
  field_simp
  subst z0
  ring

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "n" then 1/3 else if k = "p" then -1/3 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "n" then 1/3 else if k = "p" then -1/3 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionWithDenominatorConditions, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Split the rational factor without testing the orders of the powers. -/
def rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:157"
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  have s1 := quotient_shift L (s := m + -1 * 1) (r := P.pow (e*x) m * (e*x)⁻¹)
    hX (-1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  have s2 := quotient_shift L (s := n + -1 * 2) (r := P.pow (c+d*x) n * ((c+d*x)^2)⁻¹)
    hC (-2) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [s1.2, s2.2]
  refine ⟨⟨⟨s1.1, s2.1⟩, ⟨s1.1, s2.1⟩, hQ⟩, ⟨hc, hc⟩, ?_⟩
  have hQ0 := hQ
  have hXv := L.pow.ne_zero _ _ hX
  generalize P.pow (e*x) m = Xv
  have hCv := L.pow.ne_zero _ _ hC
  generalize P.pow (c+d*x) n = Cv
  obtain ⟨he, hx⟩ := mul_ne_zero_iff.mp hXv
  generalize hz0 : c+d*x = z0 at hCv ⊢
  generalize hz1 : a+b*x^2 = z1 at hQ0 ⊢
  field_simp
  subst z0 z1
  ring

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Split the rational factor without testing the orders of the powers. -/
def rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:158"
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  have s1 := quotient_shift L (s := m + -1 * 2) (r := P.pow (e*x) m * ((e*x)^2)⁻¹)
    hX (-2) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [s1.2]
  refine ⟨⟨⟨s1.1, hC⟩, ⟨s1.1, hC⟩, hQ⟩, ⟨hc, hc⟩, ?_⟩
  have hQ0 := hQ
  have hXv := L.pow.ne_zero _ _ hX
  generalize P.pow (e*x) m = Xv
  generalize P.pow (c+d*x) n = Cv
  obtain ⟨he, hx⟩ := mul_ne_zero_iff.mp hXv
  generalize hz0 : a+b*x^2 = z0 at hQ0 ⊢
  field_simp
  subst z0
  ring

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Split the rational factor without testing the orders of the powers. -/
def rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:159"
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  have s1 := quotient_shift L (s := m + -1 * 1) (r := P.pow (e*x) m * (e*x)⁻¹)
    hX (-1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  have s2 := quotient_shift L (s := n + -1 * 1) (r := P.pow (c+d*x) n * (c+d*x)⁻¹)
    hC (-1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [s1.2, s2.2]
  refine ⟨⟨⟨s1.1, s2.1⟩, ⟨s1.1, s2.1⟩, hQ⟩, ⟨hc, hc⟩, ?_⟩
  have hQ0 := hQ
  have hXv := L.pow.ne_zero _ _ hX
  generalize P.pow (e*x) m = Xv
  have hCv := L.pow.ne_zero _ _ hC
  generalize P.pow (c+d*x) n = Cv
  obtain ⟨he, hx⟩ := mul_ne_zero_iff.mp hXv
  generalize hz0 : c+d*x = z0 at hCv ⊢
  generalize hz1 : a+b*x^2 = z1 at hQ0 ⊢
  field_simp
  subst z0 z1
  ring

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Split the rational factor without testing the orders of the powers. -/
def rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:161"
    conditions := [.ne (.var "a") (.int 0)] }

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  have s1 := quotient_shift L (s := n + -1 * 1) (r := P.pow (c+d*x) n * (c+d*x)⁻¹)
    hC (-1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  have s2 := quotient_shift L (s := m + 1) (r := P.pow (e*x) m * (e*x))
    hX (1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [s1.2, s2.2]
  refine ⟨⟨⟨hX, s1.1⟩, ⟨s2.1, s1.1⟩, hQ⟩, ⟨hc, mul_ne_zero hc ((mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hX)).1)⟩, ?_⟩
  have hQ0 := hQ
  have hXv := L.pow.ne_zero _ _ hX
  generalize P.pow (e*x) m = Xv
  have hCv := L.pow.ne_zero _ _ hC
  generalize P.pow (c+d*x) n = Cv
  obtain ⟨he, hx⟩ := mul_ne_zero_iff.mp hXv
  generalize hz0 : c+d*x = z0 at hCv ⊢
  generalize hz1 : a+b*x^2 = z1 at hQ0 ⊢
  field_simp
  subst z0 z1
  ring

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Split the rational factor without testing the orders of the powers. -/
def rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:162"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] }

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions
      rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.result rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  have s1 := quotient_shift L (s := m + -1 * 1) (r := P.pow (e*x) m * (e*x)⁻¹)
    hX (-1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  have s2 := quotient_shift L (s := n + 1) (r := P.pow (c+d*x) n * (c+d*x))
    hC (1) (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  simp only [s1.2, s2.2]
  refine ⟨⟨⟨s1.1, hC⟩, ⟨s1.1, s2.1⟩, hQ⟩, ⟨hc, hc⟩, ?_⟩
  have hQ0 := hQ
  have hXv := L.pow.ne_zero _ _ hX
  generalize P.pow (e*x) m = Xv
  generalize P.pow (c+d*x) n = Cv
  obtain ⟨he, hx⟩ := mul_ne_zero_iff.mp hXv
  generalize hz0 : b*c^2+a*d^2 = z0 at hc ⊢
  generalize hz1 : a+b*x^2 = z1 at hQ0 ⊢
  field_simp
  subst z0 z1
  ring

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_real :
    rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_complex :
    rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions.body := by
  norm_num [rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionWithDenominatorConditions, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- The unguarded rule divides by zero even though the source is defined. -/
example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/2 else if k = "n" then -3/2
      else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.body ∧
    ¬ TermIsDefined .real .real env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.result := by
  norm_num [rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  constructor
  · intro j hj
    have h : (2 : ℝ) * (j : ℝ) = 1 := by linear_combination -2 * hj
    exact (show (2 : ℤ) * j ≠ 1 by omega) (by exact_mod_cast h)
  · intro j hj
    have h : (2 : ℝ) * (j : ℝ) = -3 := by linear_combination -2 * hj
    exact (show (2 : ℤ) * j ≠ -3 by omega) (by exact_mod_cast h)

/-- The unguarded rule divides by zero even though the source is defined. -/
example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/2 else if k = "n" then -3/2
      else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.body ∧
    ¬ TermIsDefined .complex .complex env rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.result := by
  norm_num [rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  constructor
  · intro j hj
    have h : (2 : ℂ) * (j : ℂ) = 1 := by linear_combination -2 * hj
    exact (show (2 : ℤ) * j ≠ 1 by omega) (by exact_mod_cast h)
  · intro j hj
    have h : (2 : ℂ) * (j : ℂ) = -3 := by linear_combination -2 * hj
    exact (show (2 : ℤ) * j ≠ -3 by omega) (by exact_mod_cast h)

end OSR.Rubi
