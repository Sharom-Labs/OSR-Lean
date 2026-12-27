module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules044To090AndUnreleasedRule120
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients.conditions rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients.body rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients.result rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, Hr, -⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : c * ((x ^ k1) ^ 2 * c + a) ≠ 0 := by
    rw [show c * ((x ^ k1) ^ 2 * c + a) = c * ((x ^ k1) ^ 2 * c + a) by ring]
    exact mul_ne_zero (H6) (hn1)
  have hn3 : x ^ k1 * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (x ^ k1 * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : I.root (-1 * a * c) 2 + -1 * c * x ^ k1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : x ^ k1 * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (x ^ k1 * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : I.root (-1 * a * c) 2 + c * x ^ k1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨H7, ⟨Hr, hp1.1⟩, hn4⟩, H7, ⟨Hr, hp1.1⟩,
      hn6⟩, ⟨⟨Hr, hn7⟩, Hr, hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.root (-1 * a * c) 2 = X3 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X3 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X3 + -1 * c * X2 = D1 at *
  generalize eD2 : X3 + c * X2 = D2 at *
  generalize eD3 : X3 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients_holds_real : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.conditions rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.body rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.result rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6, H7, Hr, -⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * (P.pow x n ^ 2 * c + a) ≠ 0 := by
    rw [show c * (P.pow x n ^ 2 * c + a) = c * (P.pow x n ^ 2 * c + a) by ring]
    exact mul_ne_zero (H7) (hn1)
  have hn3 : P.pow x n * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : I.root (-1 * a * c) 2 + -1 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : P.pow x n * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : I.root (-1 * a * c) 2 + c * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7))))
  refine ⟨⟨⟨⟨H8, H9, H10⟩, ⟨Hr, H9⟩, hn4⟩, ⟨H8, H9, H10⟩,
      ⟨Hr, H9⟩, hn6⟩, ⟨⟨Hr, hn7⟩,
      Hr, hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (-1 * a * c) 2 = X4 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X4 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X4 + -1 * c * X2 = D1 at *
  generalize eD2 : X4 + c * X2 = D2 at *
  generalize eD3 : X4 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.heads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.heads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.conditions rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.body rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.result rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8, Hr, -⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H13 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : c * (P.pow x n ^ 2 * c + a) ≠ 0 := by
    rw [show c * (P.pow x n ^ 2 * c + a) = c * (P.pow x n ^ 2 * c + a) by ring]
    exact mul_ne_zero (H8) (hn1)
  have hn3 : P.pow x n * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : I.root (-1 * a * c) 2 + -1 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : P.pow x n * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : I.root (-1 * a * c) 2 + c * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H8))))
  refine ⟨⟨⟨⟨H9, H10, H11⟩, ⟨Hr, H10⟩, hn4⟩, ⟨H9, H10, H11⟩,
      ⟨Hr, H10⟩, hn6⟩, ⟨⟨Hr, hn7⟩,
      Hr, hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H8)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (-1 * a * c) 2 = X4 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X4 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X4 + -1 * c * X2 = D1 at *
  generalize eD2 : X4 + c * X2 = D2 at *
  generalize eD3 : X4 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_real : rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_03_04UnreleasedRule120XPowerTimesBinomialPowerOverBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
