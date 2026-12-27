module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules025To052
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hpow : ∀ u : 𝕜, I.rootDefined u 2 → u ≠ 0 → P.powDefined u 3⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients.conditions rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients.body rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients.result rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨Ha, -⟩, Hb, -⟩ := hc
  have Hg1 := hpow _ Ha H1
  have Hg2 := hpow _ Hb H2
  have hn1 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
        * x ^ 2) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) Hg2 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) Hg1 3 (by norm_num))
  have hn2 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ + P.pow b 3⁻¹ * x) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) Hg2 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) Hg1 3 (by norm_num))
  have hn4 : P.pow a 3⁻¹ ^ 2 + -1 * P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨Or.inr Hg1, Or.inr Hg2⟩, hn2⟩,
      ⟨Or.inr Hg1, Or.inr Hg2⟩, ⟨⟨Or.inr Hg1,
      Or.inr Hg1, Or.inr Hg2⟩, Or.inr Hg2⟩, hn4⟩,
      ⟨⟨⟨Or.inr Hg1, Or.inr Hg2⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne Hg1))) ((L.pow_ne Hg2))⟩, ⟨Or.inr Hg1, Or.inr Hg2⟩, mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne Hg1))) ((L.pow_ne Hg2))⟩, ?_⟩
  have hx1 : P.pow a 3⁻¹ ≠ 0 := (L.pow_ne Hg1)
  have hx2 : P.pow b 3⁻¹ ≠ 0 := (L.pow_ne Hg2)
  have hs1 := L.root_power_pow_eq_self (p := 3⁻¹) Hg1 3 (by norm_num)
  have hs2 := L.root_power_pow_eq_self (p := 3⁻¹) Hg2 3 (by norm_num)
  generalize P.pow a 3⁻¹ = X1 at *
  generalize P.pow b 3⁻¹ = X2 at *
  obtain rfl : a = X1 ^ 3 := by linear_combination -hs1
  obtain rfl : b = X2 ^ 3 := by linear_combination -hs2
  generalize eD1 : X1 + X2 * x = D1 at *
  generalize eD2 : X1 ^ 2 + -1 * X1 * X2 * x + X2 ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : (X1 ^ 3) + (X2 ^ 3) * x ^ 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients_holds_real : rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real fun _ h h0 => Or.inl (lt_of_le_of_ne h.2 (Ne.symm h0))

theorem rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi01_01_03_02Rule032XOverCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex fun _ h h0 => Or.inl (h.2.resolve_right h0)

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients.conditions rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients.body rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients.result rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3⟩ := hc
  obtain rfl : m = 4 * (k1 : 𝕜) + 2 := by linear_combination 4 * hi1
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hz1 : x ^ (4 * k1 + 2) = (x ^ k1) ^ 4
      * x ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 2 (by ring)
          (by simp only [zpow_ofNat])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2) (r := (x ^ k1) ^ 4 * x ^ 2) (4
      * k1 + 2) (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 3) (r := (x ^ k1) ^ 4 * x⁻¹) (4
      * k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹)
      * (a + b * x ^ 4)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 3 + -1) (r := (x ^ k1) ^ 4
      * (x ^ 2)⁻¹) (4 * k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 4) (5
      * 4⁻¹) * ((a + b * x ^ 4) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 4) (r := (x ^ k1) ^ 4
      * (x ^ 2)⁻¹) (4 * k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : 2 * (k1 : 𝕜) - 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 - 1 ≠ 0)
  have hx1 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : b * (4 * (k1 : 𝕜) + 2 + -1 * 4) * (P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b
      * x ^ 4)⁻¹) ≠ 0 := by
    rw [show b * (4 * (k1 : 𝕜) + 2 + -1 * 4) * (P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b
        * x ^ 4)⁻¹) = (2 * P.pow (a + b * x ^ 4) (5 * 4⁻¹) * b * (2 * (k1 : 𝕜) - 1)) / ((a + b
        * x ^ 4)) by (generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H3)) (hn1))
        ((L.pow.ne_zero _ _ H5))
  have hn3 : b * (4 * (k1 : 𝕜) + 2 + -1 * 4) ≠ 0 := by
    rw [show b * (4 * (k1 : 𝕜) + 2 + -1 * 4) = 2 * b * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp6.1, Or.inr H5, H6⟩, ⟨⟨hp2.1, Or.inr hp3.1, hn2⟩, hn3⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : 4 * (k1 : 𝕜) + 2 + -1 * 4 ≠ 0 := by
    rw [show 4 * (k1 : 𝕜) + 2 + -1 * 4 = 2 * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  have hx3 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : 4 * (k1 : 𝕜) + 2 + -1 * 4 = D1 at *
  generalize eD2 : a + b * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients_holds_real : rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients_holds_complex : rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.conditions rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.body rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.result rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨hs, hs0⟩, ha, -, ⟨-, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨h1, h2⟩ := hF
  have h3 := Hp 3⁻¹
  have h7 := L.pow_ne h3
  have hd : 2 * (I.ext.fn "s" [b, a] * P.pow (b * a⁻¹) 3⁻¹) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero hs0 h7))
  refine ⟨⟨⟨h1, h2⟩, ⟨⟨L.rootDefined_ofNat 3, hs⟩, hs, ha, Or.inr h3⟩, h1, h2⟩,
    ⟨⟨⟨L.rootDefined_ofNat 3, hs⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ?_⟩
  generalize I.ext.fn "s" [b, a] = s at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = r at *
  generalize I.root 3 2 = q at *
  generalize I.root (a + b * x ^ 6) 2 = X at *
  field_simp
  ring

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.heads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.heads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients.conditions rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients.body rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients.result rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨H3, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ⟨H1, Or.inr (Hp _)⟩, H4, H5⟩,
      ⟨⟨⟨H1, Or.inr (Hp _)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩, ⟨H1, Or.inr (Hp _)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩, ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (Hp _))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients_holds_real : rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
