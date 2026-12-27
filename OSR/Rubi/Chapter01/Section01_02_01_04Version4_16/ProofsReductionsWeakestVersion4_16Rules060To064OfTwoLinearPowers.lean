module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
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

theorem rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.conditions rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.body rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.result rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_real : rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_complex : rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.conditions rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.body rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.result rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_real : rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_complex : rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : c * f ^ 2 + a * g ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H3⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨hn1, hn1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : c * f ^ 2 + a * g ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
