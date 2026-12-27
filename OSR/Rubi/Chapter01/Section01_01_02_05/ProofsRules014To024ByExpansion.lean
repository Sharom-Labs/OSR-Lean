module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules014To024
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients.conditions rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients.body rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients.result rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H3, H4, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H9 hr1)) (H11)
  refine ⟨⟨⟨H10, H9, (L.root_ne_zero H9 hr1)⟩, H10, H9, hn2⟩, ⟨H8, H8⟩, ?_⟩
  have hr2 : e + f * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hx1 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H10 hr2)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hr1)
  have hs1 := L.root_sq _ H9
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_real : rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_complex : rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients.conditions rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients.body rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients.result rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : I.root (c + d
      * x ^ 2) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2)) * h)
  have hn2 : I.root (e + f
      * x ^ 2) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (c + d * x ^ 2) 2 * (a + b * x ^ 2)) * h)
  have hn3 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * x ^ 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2) * h)
  have hn5 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn4)
  refine ⟨⟨⟨⟨H10, H11⟩, hn3⟩, H11, H10, hn5⟩, ⟨H9, H9⟩, ?_⟩
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H11
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : e = -(f * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * (-(f * x ^ 2) + X2 ^ 2) + -1 * a * f = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients_holds_real : rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients_holds_complex : rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients.conditions rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients.body rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients.result rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))) (H9)
  refine ⟨⟨⟨H8, hr1, hn1⟩, H8, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨pow_ne_zero _ (H6),
      pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients_holds_real : rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients_holds_complex : rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule024TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients.conditions rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients.body rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients.result rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hr2 : e + f * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H5 H6
  have hn1 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H8 hr2))
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (e + f * x ^ 2) 2 * h)
  have hn3 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr1)) ((L.root_ne_zero H8 hr2))) (hn2)
  refine ⟨⟨⟨⟨H7, H8⟩, hn1⟩, ⟨H7, H8⟩, hn3⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hr2)
  have hn4 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients_holds_real : rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients_holds_complex : rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
