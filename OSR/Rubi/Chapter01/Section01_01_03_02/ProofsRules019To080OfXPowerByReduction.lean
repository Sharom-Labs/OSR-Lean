module

public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DenominatorOf
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.RootLeaves
import OSR.Toolkit.ScaledRoot

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.x rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.result
      rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"c", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _ (List.mem_of_getElem? (i := 0)
    rfl)))) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.x rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.result
      rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, Ho1, -, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp4 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp6 := L.shift (v := c * x) (e := m + (k1 : 𝕜)) (r := P.pow (c * x) m * (c ^ k1
      * x ^ k1)) 1 k1 H4 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H6 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + -1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + -1 * 1) (r := P.pow (a + b * x ^ k1) p
      * (a + b * x ^ k1)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : c * (m + 1) ≠ 0 := by
    rw [show c * (m + 1) = c * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : c ^ k1 * (m + 1) ≠ 0 := by
    rw [show c ^ k1 * (m + 1) = c ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 H1)) (hn1)
  refine ⟨⟨hp6.1, hp1.1, hp8.1⟩, ⟨⟨⟨hp2.1, hp1.1, H6⟩, hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a + b * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule019XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + -1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + -1 * 1) (r := P.pow (a + b * x ^ k1) p
      * (a + b * x ^ k1)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨H6, hp1.1, hp6.1⟩, ⟨⟨⟨hp2.1, hp1.1, H8⟩, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : a + b * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule021XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Hg2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1
      * 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1
      * 1) (r := P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨H9, H10, hp6.1⟩, H10, hp7.1⟩, ⟨⟨⟨⟨hp1.1, H10, H11⟩, H10, H13⟩, mul_ne_zero (H2) (H1)⟩,
      H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : a2 + b2 * P.pow x ((k1 : 𝕜) / 2) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : -(a2 * b1) / b2 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : m + 2 * ((k1 : 𝕜) / 2) * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule022XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, Ho2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (c * x) m * ((c ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H7 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show b * (k1 : 𝕜) * (p + 1) = b * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) ((L.root_of_pos _ Hg1).2)) (hn1)
  refine ⟨⟨hp7.1, hp1.1, hp8.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule027XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H7 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * c * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * c * (k1 : 𝕜) * (p + 1) = a * c * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H1)) ((L.root_of_pos _ Hg1).2)) (hn1)
  have hn3 : a * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * (k1 : 𝕜) * (p + 1) = a * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn1)
  refine ⟨⟨H5, hp1.1, hp5.1⟩, ⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule030XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H5 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * (-(a2 * b1) / b2) * a2 * c * ((k1 : 𝕜) / 2) * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * c * ((k1 : 𝕜) / 2) * (p + 1) = ((-1) * b1 * c
        * (k1 : 𝕜) * (p + 1) * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (H4)) (H1)) (hn1)) (hn2)) (pow_ne_zero _ H6)) (H7)
  have hn4 : 2 * (-(a2 * b1) / b2) * a2 * ((k1 : 𝕜) / 2) * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * ((k1 : 𝕜) / 2) * (p + 1) = ((-1) * b1 * (k1 : 𝕜)
        * (p + 1) * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4))
        (hn1)) (hn2)) (pow_ne_zero _ H6)) (H7)
  refine ⟨⟨⟨H8, H9, hp4.1⟩, H9, hp5.1⟩, ⟨⟨⟨⟨hp1.1, H9, hp4.1⟩, H9, hp5.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule031XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := c * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (c * x) m * ((c ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H9 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  refine ⟨⟨hp7.1, hp1.1, H9⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, mul_ne_zero (H5) (H1)⟩, hp4.1,
      mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + (k1 : 𝕜) * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule057XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp4 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp6 := L.shift (v := c * x) (e := m + (k1 : 𝕜)) (r := P.pow (c * x) m * (c ^ k1
      * x ^ k1)) 1 k1 H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H7 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * c * (m + 1) ≠ 0 := by
    rw [show a * c * (m + 1) = a * c * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * c ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * c ^ k1 * (m + 1) = c ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H1)) (H2)) (hn1)
  refine ⟨⟨hp6.1, hp1.1, H7⟩, ⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.heads rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_03_02Rule061XPowerTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp5 := L.shift (v := c * x) (e := m + 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m * (c ^ k1
      * x ^ k1)) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1
      * 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + -1
      * 1) (r := P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : c * (m + 1) ≠ 0 := by
    rw [show c * (m + 1) = c * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : c ^ k1 * (m + 1) ≠ 0 := by
    rw [show c ^ k1 * (m + 1) = c ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 H2)) (hn1)
  refine ⟨⟨⟨hp5.1, H9, hp8.1⟩, H9, hp9.1⟩, ⟨⟨⟨⟨hp1.1, H9, H10⟩, H9, H12⟩, hn2⟩, hp2.1, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c * x) m * b2 ^ 2 * p
      * (k1 : 𝕜))) / ((m + 1) * (-(P.pow x ((k1 : 𝕜) / 2) * b2) + a2) * (P.pow x ((k1 : 𝕜) / 2)
      * b2 + a2))) (pow_fraction_pow_denominator L H9 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : -(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : a2 + b2 * P.pow x ((k1 : 𝕜) / 2) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : -(P.pow x ((k1 : 𝕜) / 2) * b2) + a2 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2) = (-(P.pow x ((k1 : 𝕜) / 2)
        * b2) + a2) * (-b1 / b2)
            by (generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *; field_simp; ring), h, zero_mul])
  have hn6 : -(P.pow x ((k1 : 𝕜) / 2) * b2) + a2 ≠ 0 := fun h => hn5 (by linear_combination h)
  rw [show P.pow x ((k1 : 𝕜) / 2) * b2 + a2 = a2 + b2 * P.pow x ((k1 : 𝕜) / 2) by ring]
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : -(a2 * b1) / b2 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : -(X1 * b2) + a2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule020XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, Ho2, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2) + -1 * 1) (r := c ^ k1
      * c⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1 + -1) (r := P.pow (c
      * x) m * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H5 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * b1 * b2 * ((k1 : 𝕜) / 2) * (p + 1) ≠ 0 := by
    rw [show 2 * b1 * b2 * ((k1 : 𝕜) / 2) * (p + 1) = b1 * b2 * (k1 : 𝕜) * (p + 1) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H7)) (hn1)) (hn2)
  refine ⟨⟨⟨hp6.1, H9, hp7.1⟩, H9, hp8.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp7.1⟩, H9, hp8.1⟩, hn3⟩, hp3.1,
      hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c
      * x) m) / x ^ k1) (pow_fraction_pow_denominator L H9 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule029XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H9)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2) + -1 * 1) (r := c ^ k1
      * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2) + 1 + -1) (r := P.pow (c
      * x) m * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c * x) (e := m + -1 * 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  refine ⟨⟨⟨hp6.1, H11, H12⟩, H11, H14⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H11, hp7.1⟩, H11, hp8.1⟩,
      mul_ne_zero (mul_ne_zero (H5) (H9)) (H1)⟩, hp3.1, mul_ne_zero (mul_ne_zero (H5) (H9)) (H1)⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c
      * x) m) / x ^ k1) (pow_fraction_pow_denominator L H11 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : m + 2 * ((k1 : 𝕜) / 2) * p + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule059XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp5 := L.shift (v := c * x) (e := m + 2 * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) m * (c ^ k1
      * x ^ k1)) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : -(a2 * b1) / b2 * a2 * c * (m + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * c * (m + 1) = ((-1) * b1 * c * (m + 1)
        * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1))
        (hn1)) (pow_ne_zero _ H6)) (H7)
  have hn3 : -(a2 * b1) / b2 * a2 * c ^ k1 * (m + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * c ^ k1 * (m + 1) = ((-1) * c ^ k1 * b1 * (m + 1)
        * a2 ^ 2) / (b2) by (generalize c ^ k1 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        ((zpow_ne_zero k1 H1))) (H3)) (hn1)) (pow_ne_zero _ H6)) (H7)
  refine ⟨⟨⟨hp5.1, H9, H10⟩, H9, H12⟩, ⟨⟨⟨⟨hp1.1, H9, hp6.1⟩, H9, hp7.1⟩, hn2⟩, hp2.1, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c * x) m * b2 ^ 2 * (m + p
      * (k1 : 𝕜) + (k1 : 𝕜) + 1))) / ((m + 1)
      * a2 ^ 2)) (pow_fraction_pow_denominator L H9 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) m = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_02Rule063XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

/-! Roots of `x` and `c x` in rules with two linear terms -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The root of `x` whose index is the denominator of `2 n`, times `x ^ m`. -/
theorem rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine substitutionHoldsForAllExponents_root_of_denominator_two_mul_n K A L D (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2) fun env v y k j hk hy hd hp hn => ?_
  have hc : ∀ s, s ≠ "x" → EqualValues I P (Function.update env "x" v) (Function.update env "x" y)
      (.var s) (.var s) := fun s hs =>
    .var ((Function.update_of_ne hs _ _).trans (Function.update_of_ne hs _ _).symm)
  refine .mul_right ?_ (.pow (.app2 .add (hc "a2" (by decide)) (.app2 .mul (hc "b2" (by decide)) hn))
    (hc "p" (by decide)) (by decide))
  refine .mul_right ?_ (.pow (.app2 .add (hc "a1" (by decide)) (.app2 .mul (hc "b1" (by decide)) hn))
    (hc "p" (by decide)) (by decide))
  intro h
  obtain ⟨d₁, e₁⟩ := hd _ rfl
  obtain ⟨h₀, h₀'⟩ := hp "m" (by decide) (by simpa [Expr.closed, evalWithPowers] using h.2.2)
  obtain ⟨d₂, e₂⟩ := evalWithPowers_pow_shifted_exponent (k := j) (e := .app2 .add (.app2 .mul (denominatorHeadExpression twoTimesN)
    (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))
    K (Function.update_self "x" y env) hy ⟨⟨d₁, trivial, trivial⟩, trivial, trivial⟩ (by
      simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_int, evalWithPowers_var, e₁]
      rw [Function.update_of_ne (by decide), hk]
      push_cast
      ring) h₀
  refine ⟨d₂, ?_⟩
  rw [e₂, h₀', show evalWithPowers I P (Function.update env "x" v) (.pow (.var "x") (.var "m")) =
    P.pow v (env "m") by simp [evalWithPowers]]
  field_simp

theorem rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

/-- The powers of `x` in terms of `y ^ k = c x`, over ℝ. -/
theorem rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE =>
    substitutionHoldsForAllExponents_root (g := .app2 .mul (.var "c") (.var "x")) (m := "m")
      (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
      (hE Heads.denominator (by simp [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)
      (.inr (.inl ⟨"c", by decide, by decide, fun _ hc =>
        env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide)
      (fun _ hc => (hc _ (List.mem_of_getElem? (i := 3) rfl)).2) fun env hc q v y w r =>
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (hc (.nint (.var "m")) (List.mem_of_getElem? (i := 4) rfl)).2 ⟨k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 h⟩
      .mul_right (.mul_right (.root_pow (PowerDerivativeLaws.realWithHeads E) r)
        (.pow (.app2 _ (.var rfl) (.scaled_pow r hm (by decide))) (.var rfl) (by decide)))
        (.pow (.app2 _ (.var rfl) (.scaled_pow r hm (by decide))) (.var rfl) (by decide))⟩

end

end OSR.Rubi
