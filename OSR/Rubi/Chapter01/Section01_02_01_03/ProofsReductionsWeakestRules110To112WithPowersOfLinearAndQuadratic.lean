module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
public import OSR.Toolkit.HalfShift
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.conditions rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.body rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.result rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hF
  obtain ⟨hr1, hp2⟩ := S (f + g * x) n (by simpa using hc) H1
  have hv : f + g * x ≠ 0 := L.pow.ne_zero _ _ H1
  simp only [hp2.2, and_true]
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x) * h)
  have hn2 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero hr1 hv))
  have hn3 : d + e * x ≠ 0 := fun h => H3 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn4 : d + e * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero hr1 hv)
  generalize I.root (f + g * x) 2 = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  field_simp

theorem rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_real : rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_complex : rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule112LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.conditions rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.body rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.result rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hn1 : d * g - e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : e * (e * f + -1 * d * g) ≠ 0 := by
    rw [show e * (e * f + -1 * d * g) = (-1) * e * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H5⟩, H3, hp2.1⟩, ⟨hn2, hn2⟩, ?_⟩
  have hn3 : e * f + -1 * d * g ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real : rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex : rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.conditions rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.body rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.result rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H4⟩, hp1.1, H3⟩, ⟨hn2, hn2⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real : rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex : rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
