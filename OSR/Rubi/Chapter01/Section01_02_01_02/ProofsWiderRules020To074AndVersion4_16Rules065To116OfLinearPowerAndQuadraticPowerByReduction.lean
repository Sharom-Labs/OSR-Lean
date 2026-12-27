module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules007To074AndVersion4_16Rules065To116
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable section

namespace OSR.Rubi

end OSR.Rubi

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.result OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm, rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H4 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p * (a + (-1)
      * 2 * c * d / -e * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H2)⟩,
      mul_ne_zero (pow_ne_zero _ (H5)) (H2)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun k => if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable section

namespace OSR.Rubi

end OSR.Rubi

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.result OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H3, H5⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable section

namespace OSR.Rubi

end OSR.Rubi

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.result
        OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm, rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H5 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p * (a + (-1)
      * 2 * c * d / -e * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H6) (H3)⟩,
      mul_ne_zero (pow_ne_zero _ (H6)) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun k => if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable section

namespace OSR.Rubi

end OSR.Rubi

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.result
        OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H4, H6, H8⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H8) (H4)⟩, mul_ne_zero (H8) (H4)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable section

namespace OSR.Rubi

end OSR.Rubi

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.result
        OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H2, H5, H7⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H7) (H2)⟩, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.heads, rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.heads, rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi
