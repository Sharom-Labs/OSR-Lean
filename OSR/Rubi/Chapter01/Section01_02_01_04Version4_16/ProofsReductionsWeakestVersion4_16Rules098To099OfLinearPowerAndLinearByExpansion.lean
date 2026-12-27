module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H5⟩, H3, hp2.1⟩, ⟨mul_ne_zero (H2) (H1), mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H5⟩, H3, hp2.1⟩, ⟨mul_ne_zero (H2) (H1), mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
