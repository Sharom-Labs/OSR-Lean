module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule111XTimesQuadraticBinomialPowerTimesLinearInArctanReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules033To104WithPowersOfLinearInCoshOrArccotOrArctan -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules059To064OfQuadraticBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules065To067WithPowersOfXAndQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules069To070OfXAndQuadraticBinomialSquaredByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules071To072OfXSquaredAndQuadraticBinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules075To076OfXPowerAndQuadraticBinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules105To106OfXPowerAndQuadraticBinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules112To115OfX -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules116To119WithPowersOfXAndQuadraticBinomialByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules120To122WithPowersOfQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules138To152OfXByExpansion -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.body rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.result rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨Hg1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H7, H8⟩, ⟨hp1.1, H7, H8⟩, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination f * h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_real : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_complex : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.conditions rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.body
        rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.result rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨Hg1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H7, H8⟩, ⟨hp1.1, H7, H8⟩, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination f * h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy_holds_complex : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_of_laws_reduction [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.conditions rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.body rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.result rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat,
      IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, ⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_complex : rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_of_laws_reduction InterpretationLaws.complex

theorem rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_of_laws_in_section_05_03_04 [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.conditions rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.body rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.result rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Toolkit.arctangentExpression, AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, ⟨H1, H2⟩, H3, H4⟩, ?_⟩
  ring

theorem rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_complex : rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_of_laws_in_section_05_03_04 InterpretationLaws.complex

theorem rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_of_laws_reduction [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.conditions rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.body rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.result rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, H2⟩, (L.pow.ne_zero _ _ H1)⟩, ⟨⟨H1, H2⟩, H3, H4⟩, (L.pow.ne_zero _ _ H1)⟩, ?_⟩
  ring

theorem rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_complex : rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_of_laws_reduction InterpretationLaws.complex

theorem rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_of_laws_in_section_05_03_04 [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.conditions rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.body rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.result rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion, Toolkit.productExpression,
      Toolkit.logarithmExpression, powerExpression,
      Toolkit.sumExpression, Toolkit.arctangentExpression, AllConditionsHold,
      AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6⟩ := hF
  refine ⟨⟨⟨⟨H1, H2⟩, (L.pow.ne_zero _ _ H1)⟩, ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, (L.pow.ne_zero _ _ H1)⟩,
      ?_⟩
  ring

theorem rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_complex : rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_of_laws_in_section_05_03_04 InterpretationLaws.complex

end OSR.Rubi
