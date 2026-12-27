module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules025To093OfXPowerAndBinomialPower

@[expose] public section

/-! # Partial-fraction expansions with unrestricted source order -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.heads : List HeadSemantics := rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansion.heads

theorem rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.conditions rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.body rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.result rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H9, hroot, hx1⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H15 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H15 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ hroot)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ hroot)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H11, H12⟩, ⟨hroot, H11⟩, hn4⟩, ⟨H10, H11, H12⟩,
      ⟨hroot, H11⟩, hn6⟩, ⟨⟨hroot,
      hx1⟩, hroot,
      hx1⟩, ?_⟩
  have hs1 := L.root_sq _ hroot
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X4 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X4 + 2 * c * X2 = D1 at *
  generalize eD2 : b + X4 + 2 * c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X4 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.heads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.heads, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansion.heads, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate],
      fun E _ => rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.heads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.heads, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansion.heads, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate],
      fun E _ => rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "n2" then 2 else if k = "b" then 3 else if k = "c" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateWithFewerSelectionTests, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.heads : List HeadSemantics := rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansion.heads

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.conditions rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.body rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.result rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hroot, hx1⟩ := hc
  have H7 : c ≠ 0 := by
    intro h
    have hs := L.root_sq _ hroot
    exact pow_ne_zero 2 hx1 (by simpa [h] using hs)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * (P.pow x n ^ 2 * c + a) ≠ 0 := by
    rw [show c * (P.pow x n ^ 2 * c + a) = c * (P.pow x n ^ 2 * c + a) by ring]
    exact mul_ne_zero (H7) (hn1)
  have hn3 : P.pow x n * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ hroot)
  have hn4 : I.root (-1 * a * c) 2 + -1 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : P.pow x n * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ hroot)
  have hn6 : I.root (-1 * a * c) 2 + c * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) hx1
  refine ⟨⟨⟨⟨H8, H9, H10⟩, ⟨hroot, H9⟩, hn4⟩, ⟨H8, H9, H10⟩,
      ⟨hroot, H9⟩, hn6⟩, ⟨⟨hroot, hn7⟩,
      hroot, hn7⟩, ?_⟩
  have hs1 := L.root_sq _ hroot
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (-1 * a * c) 2 = X4 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X4 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X4 + -1 * c * X2 = D1 at *
  generalize eD2 : X4 + c * X2 = D2 at *
  generalize eD3 : X4 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.heads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.heads, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansion.heads, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate],
      fun E _ => rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.heads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.heads, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansion.heads, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate],
      fun E _ => rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "n2" then 2 else if k = "a" then -1 else if k = "c" then 4 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateWithFewerSelectionTests, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  intro h
  exact h.2 ⟨1, by norm_num [evalWithPowers]⟩

end OSR.Rubi
