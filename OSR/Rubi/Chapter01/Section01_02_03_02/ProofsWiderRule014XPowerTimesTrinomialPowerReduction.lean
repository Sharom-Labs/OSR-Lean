module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import OSR.Toolkit.Algebraic
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.TrinomialProducts
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unnecessarySeqFocus false

open OSR OSR.Calculus Filter Topology

private def rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1 : CalculusRule where
  id := "integration.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9221
  description := "rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction with NeQ[Multiply[d, Add[m, Multiply[2, n, p], 1]], 0]"
  provenance := OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests.provenance

end

section

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unnecessarySeqFocus false

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction
  _root_.OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1.conditions
      rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1.body
      rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1.result rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hs, hdd, -, -, -, -⟩ := hcs
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX, hN⟩, ⟨hN, hN2⟩, hT.mono fun x h => K.defined_add_neg_one h⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, ⟨hN, hN2⟩, hT⟩, Or.inl ⟨hdd, hs⟩⟩, Or.inl hs⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul (Toolkit.hasDerivAt_pow_trinomial K hN0
    hN2.self_of_nhds hT.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : m + 2 * n * p + 1 = s at *
  field_simp
  subst hz hr
  ring

private theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

private theorem rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1.HoldsForAllExponents .complex :=
  rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests_holds_complex : OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_complex

theorem OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests, OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun k => if k = "n" then (1/2) else 1
    AllConditionsHold .complex .complex env rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
  intro z h
  have hr := congrArg Complex.re h
  norm_num [Complex.div_re] at hr
  have hz : (2 : ℝ) * (z : ℝ) = 1 := by linarith
  exact ((by omega : 2 * z ≠ 1) (by exact_mod_cast hz)).elim

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "n" then (1/2) else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReductionWithFewerSelectionTests, rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
  intro z h
  have hz : (2 : ℝ) * (z : ℝ) = 1 := by linarith
  exact ((by omega : 2 * z ≠ 1) (by exact_mod_cast hz)).elim

end OSR.Rubi
