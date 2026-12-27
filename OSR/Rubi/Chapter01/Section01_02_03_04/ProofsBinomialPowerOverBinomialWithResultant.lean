module
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules069To071OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules072To073OfXPowerAndBinomialPower
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Binomial power over binomial with resultant -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:66"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H9 H11 ⊢
  have hp5 := L.shift (v := a + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + c
      * (x ^ k1) ^ 2) p * (a + c * (x ^ k1) ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp2.1⟩, hp1.1, H9⟩, ⟨hp4.1, hp1.1, hp5.1⟩, hp2.1, H11⟩, ⟨⟨hp3.1, H6⟩, hp3.1,
      H6⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, rubi01_02_03_04Rule070XPowerTimesBinomialPowerOverBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate with
    id := "integration.rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:68"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.body rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.result rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 H10 ⊢
  have hp5 := L.shift (v := a + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + c
      * (x ^ k1) ^ 2) p * (a + c * (x ^ k1) ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp2.1⟩, hp1.1, H8⟩, ⟨hp4.1, hp1.1, hp5.1⟩, hp2.1, H10⟩, ⟨⟨hp3.1, H5⟩, hp3.1,
      H5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyWithIntegralMonomialOrder, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopy,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

/-- The formula without the original rule-selection tests. -/
def rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder : CalculusRule :=
  { rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:72"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.result rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true] at H8 H10 ⊢
  have hp5 := L.shift (v := a + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + c * (x ^ k1) ^ 2) p * (a + c * (x ^ k1) ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  refine ⟨⟨⟨⟨hp4.1, hp2.1⟩, hp1.1, H8⟩, ⟨hp4.1, hp1.1, hp5.1⟩, hp2.1, H10⟩, ⟨⟨hp3.1, H5⟩, hp3.1, H5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_real : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .real := rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_complex : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  all_goals exact ⟨0, by norm_num⟩

end OSR.Rubi
