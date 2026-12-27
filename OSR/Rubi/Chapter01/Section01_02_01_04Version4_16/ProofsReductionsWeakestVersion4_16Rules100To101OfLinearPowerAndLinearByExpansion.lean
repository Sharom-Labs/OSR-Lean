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

theorem rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H4⟩, hp1.1, H3⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H4⟩, hp1.1, H3⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
