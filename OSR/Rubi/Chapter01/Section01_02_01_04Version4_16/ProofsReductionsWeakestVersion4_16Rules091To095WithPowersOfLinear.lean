module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules068To093WithSqrtOfLinearOrQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.body rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.result rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hn1 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (d + e * x) * h)
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))
  have hn6 : d + e * x ≠ 0 := fun h => H5 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))) (hn6)
  refine ⟨⟨⟨⟨H3, H4⟩, hn5⟩, ⟨H3, H4⟩, hn7⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H3 hn4)
  have hn8 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H3
  generalize I.root (f + g * x) 2 = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
