module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsProportionalBinomials -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues -- shake: keep (named in a real_defined tactic argument)
import OSR.Toolkit.SampleValues -- shake: keep (named in a real_defined tactic argument)

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.3.5 #21 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion_not_holds_real : ¬rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion h
    (by simp [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, List.lookup])
    (fun s => 1)
    (by real_defined [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
        Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.body rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.result rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨H1, Hg1⟩, ⟨H2, Hg2⟩, H3, H4, H5, H6, H7, H8⟩ := hc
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

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule014TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.conditions rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.body rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.result rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hr1 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr1)) (H9)
  refine ⟨⟨⟨H8, H7, (L.root_ne_zero H7 hr1)⟩, H8, H7, hn2⟩, ⟨H6, H6⟩, ?_⟩
  have hr2 : e + f * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := e) (b := f) 1 (f := fun y => e + f * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hx1 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hr2)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hs1 := L.root_sq _ H7
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule015TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

/-- RUBI 1.1.3.5 #16, with b e - a f ≠ 0. -/
def rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200595
  description := "RUBI 1.1.3.5 #16"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#16"

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨H1, Hg1⟩, ⟨H2, Hg2⟩, H3, H4, H5, H6, H7, H8, H9⟩ := hc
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

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule016OneOverProductOfQuadraticBinomialAndTwoSqrtsOfQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.conditions rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.body rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.result rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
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

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_real : rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_complex : rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule021ThreeQuadraticBinomialPowersExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
