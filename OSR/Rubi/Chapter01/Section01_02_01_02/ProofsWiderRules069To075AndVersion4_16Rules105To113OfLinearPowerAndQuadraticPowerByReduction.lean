module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.result OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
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
  refine ⟨⟨H6, hp4.1⟩, ⟨⟨⟨hp1.1, H7⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.result
        OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H4, H5⟩ := hc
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
  refine ⟨⟨H9, hp4.1⟩, ⟨⟨⟨hp1.1, H10⟩, mul_ne_zero (H5) (H4)⟩, mul_ne_zero (H5) (H4)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.heads, rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def _root_.OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads := OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.result
        OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H2, H4⟩ := hc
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
  refine ⟨⟨H8, hp4.1⟩, ⟨⟨⟨hp1.1, H9⟩, mul_ne_zero (H4) (H2)⟩, mul_ne_zero (H4) (H2)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.heads, rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.heads, OSR.Rubi.rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.heads, rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction], fun E _ =>
    rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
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
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReductionWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi
