module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! Reduction with four square roots of linear forms. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "A" = A, env "B" = B at *
  obtain ⟨he, b0, B0, d0, f0, h0⟩ := hc
  obtain ⟨ha, ⟨⟨hc, hE⟩, hg⟩, hCeg⟩ := hF
  have neA : a + b * x ≠ 0 := by
    intro hz
    refine E.quadratic a b 0 x ?_ ?_ ?_
    · exact hN.mono fun v hv => by simpa only [zero_mul, add_zero] using hv.1
    · simpa only [mul_zero, sub_zero] using pow_ne_zero 2 b0
    · simpa only [zero_mul, add_zero] using hz
  have ra := L.root_ne_zero ha neA
  have rc : I.root (c + d * x) 2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hCeg)
  have re : I.root (e + f * x) 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hCeg)
  have rg : I.root (g + h * x) 2 ≠ 0 := right_ne_zero_of_mul hCeg
  have nc := L.ne_zero_of_root_ne_zero hc rc
  have ne := L.ne_zero_of_root_ne_zero hE re
  have ng := L.ne_zero_of_root_ne_zero hg rg
  have H := L.shift (v := a + b * x) (e := 3 * 2⁻¹) (r := (a + b * x) * I.root (a + b * x) 2)
    1 1 (show P.powDefined (a + b * x) (2⁻¹) from L.root_pow _ _ ha neA) rfl
    (by push_cast; field_simp [two_ne_zero]; ring) (by simp only [zpow_one]; rw [L.pow_half _ neA]; exact mul_comm (I.root (a + b * x) 2) (a + b * x))
  simp only [H.2]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨hE, ⟨⟨ha, hc⟩, hg⟩, mul_ne_zero (mul_ne_zero ra rc) rg⟩,
      hc, ⟨⟨Or.inr H.1, hE⟩, hg⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero neA ra) re) rg⟩
  · repeat' apply And.intro
    all_goals first | assumption | (intro; assumption) |
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero d0 f0) h0) ra |
      exact mul_ne_zero (mul_ne_zero two_ne_zero f0) h0 |
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero d0) f0) h0
  · have sa := L.root_sq _ ha
    have sc := L.root_sq _ hc
    have se := L.root_sq _ hE
    have sg := L.root_sq _ hg
    generalize I.root (a + b * x) 2 = w at ra sa ⊢
    generalize I.root (c + d * x) 2 = y at rc sc ⊢
    generalize I.root (e + f * x) 2 = z at re se ⊢
    generalize I.root (g + h * x) 2 = u at rg sg ⊢
    obtain rfl : a = w ^ 2 - b * x := by linear_combination -sa
    obtain rfl : c = y ^ 2 - d * x := by linear_combination -sc
    obtain rfl : e = z ^ 2 - f * x := by linear_combination -se
    obtain rfl : g = u ^ 2 - h * x := by linear_combination -sg
    simp only [sub_add_cancel]
    field_simp [ra, rc, re, rg, d0, f0, h0]
    linear_combination -h * w ^ 4 * he

/-- Instance: all ten coefficients are 1, at `x = 0`. -/
theorem rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_real :
    rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real QuadraticRadicandNonzeroLaw.real

/-- Instance: all ten coefficients are 1, at `x = 0`. -/
theorem rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_complex :
    rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex QuadraticRadicandNonzeroLaw.complex

end OSR.Rubi
