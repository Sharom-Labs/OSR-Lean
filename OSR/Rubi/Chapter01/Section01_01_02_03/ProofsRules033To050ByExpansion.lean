module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.RealCounterexample
import OSR.SymDeriv

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

omit [CharZero 𝕜] in
/-- 1.1.2.3 #53: rewriting as the same integral. -/
theorem rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.body rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.body rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.result rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * a * d / c := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 4 (by decide) (by norm_num))
  refine ⟨⟨⟨Or.inr H5, (L.pow_ne H5)⟩, Or.inr H5, H6⟩, ⟨H3, H3⟩, ?_⟩
  have hx1 : P.pow (a + 2 * a * d / c * x ^ 2) (3 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hn1 : c + d * x ^ 2 ≠ 0 := fun h => H6 (by linear_combination P.pow (a + 2 * a * d / c * x ^ 2) (3 * 4⁻¹) * h)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + 2 * a * d / c * x ^ 2) (3 * 4⁻¹) = X1 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_real : rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_complex : rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.body rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.result rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn1 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hr1)) (H7)
  refine ⟨⟨⟨⟨H5, H6⟩, hn1⟩, ⟨H5, H6⟩, hn1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hs1 := L.root_sq _ H5
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.body rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.result rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn2 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hr1)) (H7)
  refine ⟨⟨⟨H6, H5, (L.root_ne_zero H5 hr1)⟩, ⟨H5, H6⟩, hn2⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
