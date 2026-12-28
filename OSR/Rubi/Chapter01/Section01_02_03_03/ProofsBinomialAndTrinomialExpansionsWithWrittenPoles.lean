module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules026To028OfTrinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRule032
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules024To033
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfPower
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Binomial and trinomial expansions at their written poles -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The expansion needs the exponent balance and only the poles present in its formula. -/
def rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles : CalculusRule :=
  { rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion with
    id := "integration.rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

private theorem rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles.conditions rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles.body rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles.result rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles, rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H2⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H13 ⊢
  have hp2 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q
      * (d + e * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨H9, H10⟩, ⟨⟨H9, hp2.1⟩, H9⟩, ⟨H9, hp1.1⟩, H13⟩, ⟨H2, H2⟩, ?_⟩
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X1 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_real : rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_complex : rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.complex


/-- The expansion needs the exponent balance and only the poles present in its formula. -/
def rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles : CalculusRule :=
  { rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:25"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

private theorem rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles.conditions rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles.body rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles.result rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles, rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H10 ⊢
  have hp2 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q
      * (d + e * P.pow x n)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨H7, H8⟩, ⟨⟨H7, hp2.1⟩, H7⟩, hp1.1, H10⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : a + c * X1 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_real : rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_complex : rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.complex


/-- The expansion needs the exponent balance and only the poles present in its formula. -/
def rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles : CalculusRule :=
  { rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:68"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "c") (.int 0),
      .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles.conditions rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles.body rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles.result rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles, rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H8, Hr, Hz⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2)
        * (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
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
    exact mul_ne_zero (by norm_num) (Hz)
  refine ⟨⟨⟨⟨Hr, H9⟩, hn4⟩, ⟨Hr, H9⟩, hn6⟩,
      ⟨⟨Hr, hn7⟩, Hr, hn7⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := Hz
  have hs1 := L.root_sq _ Hr
  generalize P.pow x n = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * X1 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles_holds_real : rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles_holds_complex : rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_03_03Rule026BinomialOverTrinomialExpansionWithWrittenPoles_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)


/-- The expansion needs the exponent balance and only the poles present in its formula. -/
def rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles : CalculusRule :=
  { rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:70"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "c") (.int 0),
      .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles.conditions rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles.body rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles.result rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles, rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H8, Hr, Hz⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H13 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn1)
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
  refine ⟨⟨⟨⟨H9, H10⟩, ⟨Hr, H9⟩, hn4⟩, ⟨H9, H10⟩, ⟨Hr,
      H9⟩, hn6⟩, ⟨⟨Hr, Hz⟩,
      Hr, Hz⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := Hz
  have hs1 := L.root_sq _ Hr
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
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

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_real : rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_complex : rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionWithWrittenPoles_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)


/-- The expansion needs the exponent balance and only the poles present in its formula. -/
def rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles : CalculusRule :=
  { rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:71"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles.conditions rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles.body rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles.result rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles, rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, Hr, Hz⟩ := hc
  have H6 : c ≠ 0 := by
    rintro rfl
    apply Hz
    apply (pow_eq_zero_iff two_ne_zero).1
    simpa using L.root_sq _ Hr
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H10 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : c * (P.pow x n ^ 2 * c + a) ≠ 0 := by
    rw [show c * (P.pow x n ^ 2 * c + a) = c * (P.pow x n ^ 2 * c + a) by ring]
    exact mul_ne_zero (H6) (hn1)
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
    exact mul_ne_zero (by norm_num) (Hz)
  refine ⟨⟨⟨⟨H7, H8⟩, ⟨Hr, H7⟩, hn4⟩, ⟨H7, H8⟩, ⟨Hr,
      H7⟩, hn6⟩, ⟨⟨Hr, hn7⟩, Hr, hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := Hz
  have hs1 := L.root_sq _ Hr
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
  generalize I.root (-1 * a * c) 2 = X3 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X3 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X3 + -1 * c * X1 = D1 at *
  generalize eD2 : X3 + c * X1 = D2 at *
  generalize eD3 : X3 ^ 2 / -c + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_real : rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_complex : rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionWithWrittenPoles_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- The pole decomposition uses `x ^ n` directly, with no order or coefficient balance test. -/
def rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles : CalculusRule :=
  { rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:66"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "c") (.int 0),
      .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles.conditions rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles.body rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles.result rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles, rubi01_02_03_03Rule024BinomialOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H7, Hr, Hz⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp2 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp2.2] at H11 ⊢
  generalize P.pow x n = y at *
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ (Hr)]; ring
  have hn1 : y ^ 2 * c + y * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (y ^ 2 * c + y * b + a) ≠ 0 := by
    rw [show 4 * c * (y ^ 2 * c + y * b + a) = 4 * c * (y ^ 2
        * c + y * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * y * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * y * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * hq_1)
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * y ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * y = (1 / 2)
        * (2 * y * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * y * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * y * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * hq_1)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * y ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * y = (1 / 2) * (2
        * y * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn7 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (Hz)
  refine ⟨⟨⟨⟨Hr, H8⟩, hn4⟩, ⟨Hr, H8⟩, hn6⟩,
      ⟨⟨Hr, hn7⟩, Hr, hn7⟩, ?_⟩
  have hx2 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := Hz
  have hs1 := L.root_sq _ (Hr)
  have hn8 : ((-1) * 4 * c) ≠ 0 := by
    rw [show ((-1) * 4 * c) = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H7)
  have hd1 : ((-1) * 4 * c) ≠ 0 := hn8
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * y = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * y = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * y + c * y ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles_holds_real : rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles_holds_complex : rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_03_03Rule024BinomialOverTrinomialExpansionWithWrittenPoles_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
