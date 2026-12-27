module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRule002
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients.conditions rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients.body
      rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients.result rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq, hs, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : a + b * x = b * d⁻¹ * (c + d * x) := by
    field_simp
    linear_combination -hq
  rw [e1] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ m (hs.imp_right And.right) h1
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := m + n) 1 1 0 h5 h2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨p1.1, ⟨hd, h4⟩, by ring⟩

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_real : rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_off_all_cuts : rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_complex : rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_off_all_cuts

end OSR.Rubi
