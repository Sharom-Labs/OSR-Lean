module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules053To056OfXPowerAndQuadraticBinomialPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules049To060OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.General

@[expose] public section

/-! # Wider Rubi parameter ranges -/

namespace OSR.Rubi
open OSR.Calculus

/-- The formula on a chart without the old selection tests. -/
def rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests"
    conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

end OSR.Rubi

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

end OSR.Rubi

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.conditions rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.body rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.result rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H2, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨hp1.1, hp2.1⟩, H11⟩, ⟨H8, H8⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination f * h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_real : rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.HoldsForAllExponents .real := rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_complex : rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.HoldsForAllExponents .complex := rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    AllConditionsHold .complex .complex env rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests, rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerateWithFewerSelectionTests, rubi01_02_02_04Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]

end OSR.Rubi
