module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule025XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (proof discovery)
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower -- shake: keep (proof discovery)
import OSR.Toolkit.OpenSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * d ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * d ^ 2 * (m + 1) = a * (m + 1) * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d * x) m = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.x rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.integrals
        rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_new_integrand_defined_near (x := "x") (N := "I1") (by decide) fun env _ =>
    ⟨2⁻¹, fun v => v ^ 2, fun v hF => ?_⟩
  simp only [rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e : env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 =
      env "a" + env "b" * v ^ 2 + env "c" * (v ^ 2) ^ 2 := by ring
  rw [e] at hF ⊢
  refine ⟨?_, 2 * v, by simpa using hasDerivAt_pow 2 v, by ring⟩
  have hc : ContinuousAt (fun u => env "a" + env "b" * u + env "c" * u ^ 2) (v ^ 2) := by fun_prop
  exact hc.eventually (L.pow.defined_nhds _ _ hF)

theorem rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.conditions rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.body rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.result rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  refine ⟨⟨hp3.1, H7⟩, ⟨⟨hp1.1, hn2⟩, mul_ne_zero (H3) (pow_ne_zero _ (H2))⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction_holds_real : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.HoldsForAllExponents .real := rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction_holds_complex : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.x rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.result
        rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_new_integrand_defined_near (x := "x") (N := "I1") (by decide) fun env _ =>
    ⟨2⁻¹, fun v => v ^ 2, fun v hF => ?_⟩
  simp only [rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e : env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 =
      env "a" + env "b" * v ^ 2 + env "c" * (v ^ 2) ^ 2 := by ring
  rw [e] at hF ⊢
  refine ⟨?_, 2 * v, by simpa using hasDerivAt_pow 2 v, by ring⟩
  have hc : ContinuousAt (fun u => env "a" + env "b" * u + env "c" * u ^ 2) (v ^ 2) := by fun_prop
  exact hc.eventually (L.pow.defined_nhds _ _ hF)

theorem rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_02Version4_16Rule001XTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
