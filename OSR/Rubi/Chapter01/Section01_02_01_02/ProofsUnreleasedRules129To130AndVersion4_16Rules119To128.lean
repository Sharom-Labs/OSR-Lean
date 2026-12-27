module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_02Version4_16Rule128LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_02Version4_16Rule128LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_02Version4_16Rule128LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_02Version4_16Rule128LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.conditions rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.body rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.conditions (undefinedAtZerosOf rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.body rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.excluded) rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.result rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d + e * x ≠ 0 := fun h => H7 (by linear_combination P.pow (a + c * x ^ 2) (1 * 4⁻¹) * h)
  have hn3 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (1 * 4⁻¹) ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (1 * 4⁻¹) = (-1) * P.pow (a + c
        * x ^ 2) (1 * 4⁻¹) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne H6))) (hn1)) (hn2)
  refine ⟨⟨⟨Or.inr H6, hn3⟩, Or.inr H6, hn3⟩, ?_⟩
  have hx1 : P.pow (a + c * x ^ 2) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hn4 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.heads rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.heads], fun E _ => ⟨rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.heads rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion.heads],
      fun E _ => ⟨rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_01_02Version4_16Rule119OneOverProductOfLinearAndFourthRootOfQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.conditions rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.body rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.conditions (undefinedAtZerosOf rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.body rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.excluded) rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.result rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 4 (by decide) (by norm_num))
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d + e * x ≠ 0 := fun h => H7 (by linear_combination P.pow (a + c * x ^ 2) (3 * 4⁻¹) * h)
  have hn3 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (3 * 4⁻¹) ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (3 * 4⁻¹) = (-1) * P.pow (a + c
        * x ^ 2) (3 * 4⁻¹) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne H6))) (hn1)) (hn2)
  refine ⟨⟨⟨Or.inr H6, hn3⟩, Or.inr H6, hn3⟩, ?_⟩
  have hx1 : P.pow (a + c * x ^ 2) (3 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hn4 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) (3 * 4⁻¹) = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.heads rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.heads], fun E _ => ⟨rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.heads rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion.heads],
      fun E _ => ⟨rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_01_02Version4_16Rule120OneOverProductOfLinearAndQuadraticBinomialToThreeFourthsExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, -, ha, hc', -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : I.lt 0 (-1 * c) := by
    rw [neg_one_mul]
    exact L.lt_neg _ hc'
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  have h6 := (L.root_of_pos _ ha).1
  have h7 := L.root_sq _ h6
  have h8 := L.root_lt _ ha
  generalize I.root (-1 * c) 2 = r at *
  generalize I.root a 2 = s at *
  have h9 : a + c * x ^ 2 = (s + r * x) * (s + -1 * r * x) := by
    linear_combination -h7 + x ^ 2 * h5
  rw [h9] at h2 ⊢
  have h12 := L.conj (s + r * x) (s + -1 * r * x) s s p (.inr ⟨h8, h8⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h2
  exact ⟨⟨⟨h1, ⟨h6, h4⟩, h13⟩, ⟨h6, h4⟩, h14⟩, by rw [h12.2 h2]; ring⟩

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.conditions (undefinedAtZerosOf rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.excluded) rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn3 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H6))
  have hn1 : d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2
      * x ^ 2)⁻¹ ≠ 0 := by
    rw [show d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2
        * x ^ 2)⁻¹ = (1) / ((d + e
        * x)) by (rw [one_div]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D at *; field_simp; linear_combination eD)]
    exact div_ne_zero (one_ne_zero) ((L.pow.ne_zero _ _ H6))
  have hp2 := L.pow_eq_of_zpow_eq (v := d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1
      * e ^ 2 * x ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (d + e * x) ^ k1) (-k1) (hn1)
      (by push_cast; ring) (by
      rw [show d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2
          * x ^ 2)⁻¹ = (d + e * x) ^ (-1 : ℤ) by (rw [zpow_neg_one]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D at *; field_simp; linear_combination eD), ← zpow_mul (d + e * x), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H7, ⟨hn3, hn3⟩, hp2.1⟩, ?_⟩
  ring

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ⟨rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.heads],
      fun E _ => ⟨rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

/-- RUBI 1.2.1.2 #129, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:129"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 201700
  description := "RUBI 1.2.1.2 #129"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:129" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#129"

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate.conditions rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate.body rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate.result rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hF)
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn3⟩, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.rootDefined_of_nonneg _ Hg1),
      (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H2)⟩, (L.rootDefined_of_nonneg _ Hg1), (L.rootDefined_of_nonneg _ Hg1),
      (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H2)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H2)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate_holds_real : rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate_holds_complex : rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.1.2 #130, with -a c ≥ 0. -/
def rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:130"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 201701
  description := "RUBI 1.2.1.2 #130"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:130" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#130"

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, Hg1⟩ := hc
  have hn1 : c * (a + c * x ^ 2) ≠ 0 := by
    rw [show c * (a + c * x ^ 2) = c * (a + c * x ^ 2) by ring]
    exact mul_ne_zero (H4) (hF)
  have hn2 : c * x - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : -1 * I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : c * x + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))))
  refine ⟨⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn3⟩, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn6⟩, (L.rootDefined_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)))
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize I.root (-1 * a * c) 2 = X1 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : -1 * X1 + c * x = D1 at *
  generalize eD2 : X1 + c * x = D2 at *
  generalize eD3 : X1 ^ 2 / -c + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed cube-root ratio where its new bases are off the cut. -/
def rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting with
  id := "integration.rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]
  description := "Quadratic cube-root rewriting away from the new cuts" }

def rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = 1`, `d = 0`, near `x = 1`. -/
theorem rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, complex_root_two_defined_iff E, one_mul, inv_three_int_or_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (complex_root_two_defined_iff E _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hne : (4 : ℂ) * c ≠ 0 := mul_ne_zero (by norm_num) hc0
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    .of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    fun ⟨cut1, cut2⟩ => ?_⟩
  have pu : P.powDefined (b + q + 2 * c * t) 3⁻¹ := .inl cut1
  have pv : P.powDefined (b + -1 * q + 2 * c * t) 3⁻¹ := .inl cut2
  have pw : P.powDefined (a + b * t + c * t ^ 2) 3⁻¹ := by assumption
  have fac (x : ℂ) : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + q + 2 * c * x) * (b + -1 * q + 2 * c * x)) := by
    rw [mul_comm (b + q + 2 * c * x), quadratic_discriminant_factors hq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hu (k : ℂ) : HasDerivAt (fun x => k + 2 * c * x) (2 * c) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (2 * c)).const_add k)
  refine ⟨?_, ?_, L.hasDerivAt_product_powers_div_power_eq_zero (inv_ne_zero hne) fac (hu _) (hu _) pu pv pw, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals have nu := L.alg.ne_zero _ _ pu
  all_goals have nv := L.alg.ne_zero _ _ pv
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · simp only [mul_inv, one_mul]
    generalize P.pow (b + q + 2 * c * t) 3⁻¹ = U at nu ⊢
    generalize P.pow (b + -1 * q + 2 * c * t) 3⁻¹ = V at nv ⊢
    generalize P.pow (a + b * t + c * t ^ 2) 3⁻¹ = W at *
    generalize d + e * t = J at *
    field_simp

end

end OSR.Rubi
