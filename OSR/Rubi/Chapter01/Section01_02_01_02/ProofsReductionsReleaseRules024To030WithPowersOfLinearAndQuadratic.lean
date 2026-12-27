module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: reductions of the release list -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction.body rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction.result rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule030LinearSquaredTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e * x) ^ k1) 1 k1 H3 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = ((b * e - c * d + c * e * x)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H2)
  have hp3 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule024LinearPowerTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.conditions rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.body rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.result rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 H5
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hz1 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : (b * e - 2 * c * d) ^ (k1 - 2) = (b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c * d) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1 * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * ((b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c * d) ^ 2)⁻¹)) (k1 - 2) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz1, hz2])
  have hz3 : c ^ (k1 - 1) = c ^ k1 * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : (b * e - 2 * c * d) ^ (k1 - 1) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d)⁻¹)) (k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz4, hz5])
  have hz6 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1 * (d + e * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz6)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true] at H6 ⊢
  have hn5 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn6 : c * d + -1 * b * e + -1 * c * e * x ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hn7 : c ^ k1 * c⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show c ^ k1 * c⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = (c ^ k1 * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2) / (c) by (generalize c ^ k1 = X5 at *; generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5)))) (H2)
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))⟩, ⟨hp5.1, hp4.1, hp6.1⟩, hn6⟩, ⟨⟨⟨hp3.1, ⟨hp4.1, hr1⟩, hn7⟩, hp4.1, mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2))⟩, fun _ => (L.pow.ne_zero _ _ H5)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx3 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize (b * e - 2 * c * d) ^ k1 = X4 at *
  generalize c ^ k1 = X5 at *
  generalize eD1 : b * e - 2 * c * d = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : c * d + -1 * b * e + -1 * c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction_holds_real : rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction_holds_complex : rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, hq2, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by push_cast; ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H4 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) (-1) (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz2 : (b * e - c * d + c * e * x) ^ (-k1 - 2) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : e ^ (2 * k1 + 4) = (e ^ k1) ^ 2 * e ^ 4 := zpow_eq_of_exponent_shift (n := k1) H1 2 4 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4) := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := ((-1) * 2 * (k1 : 𝕜) - 3) / 2) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4))) (-k1 - 2) H4
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz4 : e ^ (2 * k1 + 3) = (e ^ k1) ^ 2 * e ^ 3 := zpow_eq_of_exponent_shift (n := k1) H1 2 3 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 3) (r := (e ^ k1) ^ 2 * e ^ 3) (2 * k1 + 3) (H1)
      (by push_cast; ring) (hz4)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H2 (by linear_combination h)
  have hn4 : -2 * c * d + b * e ≠ 0 := fun h => hn3 (by linear_combination h)
  have hz5 : (b * e - 2 * c * d) ^ (k1 + 2) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn3 1 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -2 * c * d + b * e) (e := (k1 : 𝕜) + 2) (r := (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2) (k1 + 2) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz5])
  have hz6 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2 * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2) (r := (e ^ k1) ^ 2 * e ^ 2) (2 * k1 + 2) (H1)
      (by push_cast; ring) (hz6)
  have hz7 : (b * e - 2 * c * d) ^ (-k1 - 1) = ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn3 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -2 * c * d + b * e) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹) (-k1 - 1) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz7])
  have hn5 : -1 * c * d + b * e + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz8 : (b * e - c * d + c * e * x) ^ (-k1 - 1) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := -1 * c * d + b * e + c * e * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e * x)⁻¹) (-k1 - 1) (hn5)
      (by push_cast; ring) (by
      rw [show -1 * c * d + b * e + c * e * x = (b * e - c * d + c * e * x) by ring, hz8])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn7 : (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) ≠ 0 := by
    rw [show (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) = (b * e - 2 * c * d) ^ 2 * (b * e - 2 * c * d) ^ k1 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn3) ((zpow_ne_zero k1 hn3))) ((L.pow.ne_zero _ _ H3))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H4))⟩, ⟨hp6.1, hp7.1⟩, (L.pow.ne_zero _ _ H3)⟩, ⟨⟨⟨⟨hp3.1, hr1⟩, hp4.1, hn7⟩, hp5.1⟩, fun _ => (L.pow.ne_zero _ _ H4)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((e ^ k1) ^ 2 * e ^ 4 * (-((b * e - 2 * c * d) ^ k1 * b * e) + 2 * (b * e - 2 * c * d) ^ k1 * c * d + (b * e - c * d + c * e * x) ^ k1 * b * e - (b * e - c * d + c * e * x) ^ k1 * c * d + (b * e - c * d + c * e * x) ^ k1 * c * e * x)) / ((b * e - 2 * c * d) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d + e * x) ^ 2 * (b * e - 2 * c * d) * (b * e - c * d + c * e * x) ^ 2)) hs1 ?_
  have hx1 : (b * e - 2 * c * d) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  have hx2 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H3))
  have hx4 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H4))
  have hx5 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx6 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn9 : b * e - c * d + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (b * e - 2 * c * d) ^ k1 = X5 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : b * e - 2 * c * d = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : b * e - c * d + c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule029LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
