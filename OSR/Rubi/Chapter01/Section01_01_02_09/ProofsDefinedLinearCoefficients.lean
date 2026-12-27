module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules028To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quadratic reductions with defined coefficient powers -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Consecutive powers of a fixed coefficient have the same definedness domain. -/
private theorem coefficient_power_shift [CharZero 𝕜] (L : InterpretationLaws I P)
    {b p : 𝕜} (h : P.powDefined b p) (j : ℤ) :
    P.powDefined b (p + j) ∧ P.pow b (p + j) = P.pow b p * b ^ j :=
  L.shift 1 j h rfl (by simp) (by simp)

/-- RUBI 1.1.2.9 #108 (4.16): the original reduction wherever its coefficient powers are defined. -/
def rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients : CalculusRule := { rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReduction with
  id := "integration.rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.pow (.var "d") (.var "m")),
    .defined (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.var "n")),
    .defined (.pow (.var "e") (.var "n")),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hTwo : ∀ u : 𝕜, P.powDefined 2 u) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.result rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients, rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨hq1, hd, hfg, he, H2⟩ := hc
  have H1 := L.pow.ne_zero _ _ he
  have hd0 := L.pow.ne_zero _ _ hd
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 H6
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := coefficient_power_shift L (hTwo m) (-1)
  have hp5 := coefficient_power_shift L hd (-2)
  have hp7 := coefficient_power_shift L he (-1)
  have hp8 := coefficient_power_shift L he (-2)
  have hp9 := coefficient_power_shift L hd (-1)
  have hp11 := coefficient_power_shift L H4 (-1)
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, zpow_neg, zpow_one, zpow_ofNat, pow_one] at hp4 hp5 hp7 hp8 hp9 hp11
  simp only [neg_one_mul]
  simp only [hp3.2, hp4.2, hp5.2, hp7.2, hp8.2, hp9.2, hp11.2, and_true] at H7 ⊢
  have hn6 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn7 : d + -e * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn9 : c ≠ 0 := fun h => H2 (by simp [h])
  have hn10 : c * (P.pow e n * e⁻¹) * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn9 (mul_ne_zero (L.pow_ne he) (inv_ne_zero H1)))
      (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hn11 : c * (P.pow e n * (e ^ 2)⁻¹) ≠ 0 :=
    mul_ne_zero hn9 (mul_ne_zero (L.pow_ne he) (inv_ne_zero hn1))
  refine ⟨⟨⟨⟨⟨⟨hp4.1, hp9.1⟩, hfg⟩, ⟨he, hp11.1⟩, H5⟩, hn7⟩, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hfg⟩, ⟨hp7.1, hr1⟩, hn10⟩, hp8.1, hn11⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.pow_ne he)
  have hx2 : I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx3 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *
  generalize P.pow 2 m = X4 at *
  generalize P.pow d m = X5 at *
  generalize P.pow (e * f + d * g) n = X6 at *
  generalize P.pow e n = X7 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : d + -e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

def rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads], fun E _ =>
    rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E) (fun _ => Or.inl (by norm_num))⟩

theorem rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads], fun E _ =>
    rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ => Or.inl (by simp [Complex.slitPlane]))⟩

/-- RUBI 1.1.2.9 #109 (4.16): the original reduction wherever its coefficient powers are defined. -/
def rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients : CalculusRule := { rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction with
  id := "integration.rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.pow (.var "d") (.app2 .add (.var "m") (.var "n"))),
    .defined (.pow (.var "e") (.var "n")),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hTwo : ∀ u : 𝕜, P.powDefined 2 u) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.result rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients, rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨hq1, hd, he, H2⟩ := hc
  have H1 := L.pow.ne_zero _ _ he
  have hd0 := L.pow.ne_zero _ _ hd
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 H5
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := coefficient_power_shift L (hTwo m) (-1)
  have hp5 := coefficient_power_shift L hd (-2)
  have hp7 := coefficient_power_shift L H4 (-1)
  have hp8 := coefficient_power_shift L hd (-1)
  have hp6 := coefficient_power_shift L he (-1)
  have hp9 := L.shift (e := -1 * n) (r := (P.pow e n)⁻¹) (-1) 0 he rfl
    (by push_cast; ring) (by simp)
  have hp10 := L.shift (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H3 rfl
    (by push_cast; ring) (by simp)
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, zpow_neg, zpow_one, zpow_ofNat, pow_one] at hp4 hp5 hp6 hp7 hp8
  simp only [neg_one_mul] at hp9 hp10 ⊢
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true] at H6 ⊢
  have hn5 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hn6 : d + -e * x ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H3)
  have hn7 : (P.pow x n)⁻¹ * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero hx1) (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn8 : c ≠ 0 := fun h => H2 (by simp [h])
  have hn9 : c * (P.pow e n * e⁻¹) * I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn8 (mul_ne_zero (L.pow_ne he) (inv_ne_zero H1)))
      (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  refine ⟨⟨⟨⟨hp7.1, ⟨⟨hp4.1, hp8.1⟩, hp9.1⟩, hp10.1⟩, hn6⟩, ⟨hp10.1, hr1⟩, hn7⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨hp6.1, hr1⟩, hn9⟩, H2⟩, fun _ => (L.pow.ne_zero _ _ H5)⟩, ?_⟩
  have hx2 : P.pow e n ≠ 0 := (L.pow_ne he)
  have hx3 : I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hx4 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx5 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize I.root (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) 2 = X3 at *
  generalize P.pow 2 m = X4 at *
  generalize P.pow d (m + n) = X5 at *
  generalize P.pow e n = X7 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : d + -e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

def rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads], fun E _ =>
    rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E) (fun _ => Or.inl (by norm_num))⟩

theorem rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.heads], fun E _ =>
    rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ => Or.inl (by simp [Complex.slitPlane]))⟩


/-- Both exponents are one half; the radicand and the linear bases are positive. -/
private def linearCoefficientSample {𝕜 : Type} [Field 𝕜] : String → 𝕜
  | "a" => -1
  | "m" | "n" => 2⁻¹
  | "x" => 2
  | _ => 1

private theorem linear_coefficient_sample_exponents [CharZero 𝕜] :
    ∀ k : ℤ, linearCoefficientSample "m" ≠ (k : 𝕜) ∧ linearCoefficientSample "n" ≠ (k : 𝕜) :=
  fun k => ⟨by simpa [linearCoefficientSample, div_eq_mul_inv] using one_half_ne_int (𝕜 := 𝕜) k,
    by simpa [linearCoefficientSample, div_eq_mul_inv] using one_half_ne_int (𝕜 := 𝕜) k⟩

private theorem rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_sample [CharZero 𝕜]
    (L : InterpretationLaws I P) (hOne : ∀ a : 𝕜, P.powDefined 1 a)
    (hTwo : ∀ a : 𝕜, P.powDefined 2 a) (hThree : ∀ a : 𝕜, P.powDefined 3 a) :
    AllConditionsHold I P linearCoefficientSample rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions ∧
      TermIsDefined I P linearCoefficientSample rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body := by
  have pow_ne := L.pow_ne (hThree (3 / 2))
  norm_num [rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients, rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, linearCoefficientSample,
    hOne, hTwo, hThree, pow_ne, zpow_ofNat]

private theorem rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_applies_real :
    AllConditionsHold FieldInterpretation.real PowerExtension.real linearCoefficientSample rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real linearCoefficientSample rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body :=
  rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_sample InterpretationLaws.real
    (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num))

private theorem rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_applies_complex :
    AllConditionsHold FieldInterpretation.complex PowerExtension.complex linearCoefficientSample rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex linearCoefficientSample rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body :=
  rubi01_01_02_09Rule027TwoLinearPowersOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_sample InterpretationLaws.complex
    (fun _ => Or.inl (by norm_num [Complex.slitPlane])) (fun _ => Or.inl (by norm_num [Complex.slitPlane])) (fun _ => Or.inl (by norm_num [Complex.slitPlane]))

private theorem rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_sample [CharZero 𝕜]
    (L : InterpretationLaws I P) (hOne : ∀ a : 𝕜, P.powDefined 1 a)
    (hTwo : ∀ a : 𝕜, P.powDefined 2 a) (hThree : ∀ a : 𝕜, P.powDefined 3 a) :
    AllConditionsHold I P linearCoefficientSample rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions ∧
      TermIsDefined I P linearCoefficientSample rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body := by
  have pow_ne := L.pow_ne (hThree (3 / 2))
  norm_num [rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients, rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReduction,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, linearCoefficientSample,
    hOne, hTwo, hThree, pow_ne, zpow_ofNat]

private theorem rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_applies_real :
    AllConditionsHold FieldInterpretation.real PowerExtension.real linearCoefficientSample rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real linearCoefficientSample rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body :=
  rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_sample InterpretationLaws.real
    (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num))

private theorem rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_applies_complex :
    AllConditionsHold FieldInterpretation.complex PowerExtension.complex linearCoefficientSample rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex linearCoefficientSample rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients.body :=
  rubi01_01_02_09Rule028XPowerTimesLinearPowerOverQuadraticBinomialToThreeHalvesReductionDefinedCoefficients_sample InterpretationLaws.complex
    (fun _ => Or.inl (by norm_num [Complex.slitPlane])) (fun _ => Or.inl (by norm_num [Complex.slitPlane])) (fun _ => Or.inl (by norm_num [Complex.slitPlane]))

/-- RUBI 1.1.2.9 #134 (4.16): no integrality test on the second linear exponent. -/
def rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients : CalculusRule := { rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.pow (.var "e") (.var "n")),
    .defined (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.conditions rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.body rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.result rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients, rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, he, hf, H2, H4⟩ := hc
  have H1 := L.pow.ne_zero _ _ he
  have hn1 := pow_ne_zero 2 H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := coefficient_power_shift L he (-1)
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one, pow_one] at hp4
  have hp6 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp3.2, hp4.2, hp6.2, hp7.2, hp8.2, and_true, mul_one]
  have hn4 : c ≠ 0 := fun h => H2 (by simp [h])
  have hn5 : d ≠ 0 := fun h => H2 (by simp [h])
  have hx1 := L.pow_ne he
  have hn6 : 2 * c * d * (P.pow e n * e⁻¹) * (m + p + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn4) hn5)
      (mul_ne_zero hx1 (inv_ne_zero H1))) H4
  have hn7 : 2 * d * P.pow e n * (m + p + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn5) hx1) H4
  refine ⟨⟨⟨hp8.1, H7⟩, ⟨⟨he, H5⟩, hf⟩, (L.pow.ne_zero _ _ H6)⟩, ⟨⟨⟨⟨hf, H6⟩, hp3.1⟩, hp4.1, hn6⟩, he, hn7⟩, ?_⟩
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize P.pow (f + g * x) n = X3 at *
  generalize P.pow (e * f + -1 * d * g) n = X5 at *
  generalize P.pow e n = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

def rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.heads rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.heads], fun E _ =>
    rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.heads rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.heads], fun E _ =>
    rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use distinct intercepts so the coefficient of the subtracted term is positive. -/
private def secondLinearSample {𝕜 : Type} [Field 𝕜] : String → 𝕜
  | "f" => 2
  | "m" => 1
  | a => linearCoefficientSample a

private theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_sample [CharZero 𝕜]
    (hOne : ∀ a : 𝕜, P.powDefined 1 a) (hThree : ∀ a : 𝕜, P.powDefined 3 a)
    (hFour : ∀ a : 𝕜, P.powDefined 4 a) :
    AllConditionsHold I P secondLinearSample rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.conditions ∧
      TermIsDefined I P secondLinearSample rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.body := by
  norm_num [rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients, rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, linearCoefficientSample, secondLinearSample,
    hOne, hThree, hFour, zpow_ofNat]

private theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_applies_real :
    AllConditionsHold FieldInterpretation.real PowerExtension.real secondLinearSample rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.conditions ∧
      TermIsDefined FieldInterpretation.real PowerExtension.real secondLinearSample rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.body :=
  rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_sample
    (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num))

private theorem rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_applies_complex :
    AllConditionsHold FieldInterpretation.complex PowerExtension.complex secondLinearSample rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.conditions ∧
      TermIsDefined FieldInterpretation.complex PowerExtension.complex secondLinearSample rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients.body :=
  rubi01_01_02_09Rule058TwoLinearPowersTimesQuadraticBinomialPowerReductionDefinedCoefficients_sample
    (fun _ => Or.inl (by norm_num [Complex.slitPlane])) (fun _ => Or.inl (by norm_num [Complex.slitPlane])) (fun _ => Or.inl (by norm_num [Complex.slitPlane]))

end

end OSR.Rubi
