module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRule019
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.5: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.conditions rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.body rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.result rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, -, H2, H3, H4, H5, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H9 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨H6, ⟨Hr, H7⟩, hn4⟩, H6, ⟨Hr, H7⟩, hn6⟩,
      ⟨⟨Hr, (L.root_ne_zero Hr H1)⟩,
      Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow x n = X1 at *
  generalize I.ext.fn "Pq" [x] = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.heads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.heads, Heads.isPolynomial],
    fun E _ => rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.heads rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients.heads, Heads.isPolynomial],
    fun E _ => rubi01_02_03_05Rule019PolynomialOverTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
