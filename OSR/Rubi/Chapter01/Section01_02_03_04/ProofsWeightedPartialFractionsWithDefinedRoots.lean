module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules043To089AndUnreleasedRule119OfXPowerAndTrinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules044To090AndUnreleasedRule120OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules043To089AndUnreleasedRule119
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules044To090AndUnreleasedRule120
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Weighted quotient expansions with written divisors -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The expansion with the exponent relation and the guards needed for its written divisors. -/
def rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots : CalculusRule :=
  { rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.conditions rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.body rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.result rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H8, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp2 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp2.2] at H13 ⊢
  have hn1 : (P.pow x n) ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * ((P.pow x n) ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * ((P.pow x n) ^ 2 * c + P.pow x n * b + a) = 4 * c * ((P.pow x n) ^ 2 * c + P.pow x n
        * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2) * (2
        * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2) * (2
        * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn7 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero Hr H1))
  refine ⟨⟨⟨H9, ⟨Hr, H11⟩, hn4⟩, H9, ⟨Hr, H11⟩,
      hn6⟩, ⟨⟨Hr, hn7⟩, Hr, hn7⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X3 * 2⁻¹ + c * X2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X3 * 2⁻¹ + c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots_holds_real : rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots_holds_complex : rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- A defined input outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "a" then 4 else if key = "b" then 5 else if key = "m" ∨ key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAnyCoefficients.conditions := by
  norm_num [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionWithDefinedRoots, rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact (intValue?_eq_some_iff _ _).2 (by norm_num)

/-- The expansion with the exponent relation and the guards needed for its written divisors. -/
def rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots : CalculusRule :=
  { rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:114"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.conditions rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.body rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.result rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots, rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, Hr, Hz⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp2 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp2.2] at H10 ⊢
  have hProd : -1 * a * c ≠ 0 := fun h =>
    Hz ((pow_eq_zero_iff two_ne_zero).1 (by rw [L.root_sq _ Hr, h]))
  have H5 := right_ne_zero_of_mul (left_ne_zero_of_mul hProd)
  have H6 := right_ne_zero_of_mul hProd
  have hn1 : (P.pow x n) ^ 2 * c + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : c * ((P.pow x n) ^ 2 * c + a) ≠ 0 := by
    rw [show c * ((P.pow x n) ^ 2 * c + a) = c * ((P.pow x n) ^ 2 * c + a) by ring]
    exact mul_ne_zero (H6) (hn1)
  have hn3 : P.pow x n * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : I.root (-1 * a * c) 2 + -1 * c * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : P.pow x n * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : I.root (-1 * a * c) 2 + c * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨H7, ⟨Hr, H8⟩, hn4⟩, H7, ⟨Hr, H8⟩,
      hn6⟩, ⟨⟨Hr, hn7⟩, Hr, hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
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

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots_holds_real : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots_holds_complex : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- A defined input outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "a" then -5 else if key = "m" ∨ key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients.conditions := by
  norm_num [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionWithDefinedRoots, rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi
