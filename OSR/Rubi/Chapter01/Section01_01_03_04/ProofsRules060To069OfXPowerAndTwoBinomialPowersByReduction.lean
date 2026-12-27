module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1 + -1) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 2) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * n * (p + 1) ≠ 0 := by
    rw [show a * b * e * n * (p + 1) = a * b * e * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H2)) (H6)) (hn1)
  have hn3 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H6)) (hn1)
  refine ⟨⟨⟨⟨H9, H10, hp4.1⟩, H10, hp8.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, H10, hp4.1⟩, H10, hp5.1⟩, hn2⟩, hn3⟩,
      ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, Hg1, Ho2, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * e * n * (p + 1) ≠ 0 := by
    rw [show a * e * n * (p + 1) = a * e * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H2)) (H6)) (hn1)
  have hn3 : a * n * (p + 1) ≠ 0 := by
    rw [show a * n * (p + 1) = a * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H6)) (hn1)
  refine ⟨⟨⟨⟨H10, H11, hp4.1⟩, H11, hp7.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H11, hp4.1⟩, H11, H14⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + 1 + -1) (r := P.pow (c + d
      * P.pow x n) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * e * n * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * e * n * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * a * e * n
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H4)) (H2)) (H6)) (hn2)
  have hn4 : a * n * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * n * (b * c + -1 * a * d) * (p + 1) = (-1) * (a * d - b * c) * a * n
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H6)) (hn2)
  refine ⟨⟨⟨⟨H10, H11, hp4.1⟩, H11, H14⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H11, hp4.1⟩, H11, hp5.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction with
  id := rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.heads

theorem rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.conditions rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.body
        rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.result rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Hg1, Hg2, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b
      * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : e * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show e * (m + n * (p + q) + 1) = e * (m + n * p + n * q + 1) by ring]
    exact mul_ne_zero (H2) (H9)
  have hn2 : m + n * (p + q) + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H11, hp6.1⟩, H11, hp7.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H11, H12⟩, H11, H14⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx3 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H14)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : c + d * X2 = D2 at *
  generalize eD3 : m + n * (p + q) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- `rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction with
  id := rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.heads

theorem rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.conditions rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.body
        rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.result rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1 + -1) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 2) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : b * e * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * e * (m + n * (p + q) + 1) = b * e * (m + n * p + n * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (H10)
  have hn2 : b * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + n * (p + q) + 1) = b * (m + n * p + n * q + 1) by ring]
    exact mul_ne_zero (H5) (H10)
  refine ⟨⟨⟨⟨H11, H12, H13⟩, H12, hp8.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, H12, hp4.1⟩, H12, hp5.1⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hn3 : m + n * (p + q) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + n * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.heads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate.heads, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
