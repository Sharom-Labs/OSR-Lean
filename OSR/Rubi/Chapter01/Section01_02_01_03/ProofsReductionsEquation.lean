module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: reductions with an equation between the parameters -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := (-p) + -1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := (-p) + 1) (r := P.pow (d + e * x) (-p) * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show g * ((-p) + -1 * n + -1 * 1) = (-1) * g * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)
  have hn4 : e ^ 2 * g * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show e ^ 2 * g * ((-p) + -1 * n + -1 * 1) = (-1) * g * e ^ 2 * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨⟨hp5.1, H5⟩, hp6.1⟩, ⟨⟨⟨⟨H4, hp1.1⟩, H6⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn5 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule072TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) 1 (k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (k1 - 1) = e ^ k1 * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hp6 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by push_cast; ring) (rfl)
  have hz3 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := hz3
  have hp7 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹)) 1 (k1 - 2) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hp10 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜) + -1 * 2) (r := (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  refine ⟨⟨⟨H5, H7⟩, ⟨⟨hp6.1, hp1.1⟩, hp2.1, hp9.1⟩, hp2.1, hp10.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H4) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2)))) (H1)⟩, hp6.1, mul_ne_zero (mul_ne_zero (H4) ((zpow_ne_zero k1 H2))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize g ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + (k1 : 𝕜) + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hv := L.pow.ne_zero _ _ H3
  have hw := L.pow.ne_zero _ _ H4
  have he : e ≠ 0 := fun h => by
    have hd : d * g = 0 := by linear_combination f * h - hq1
    exact hv (by rw [(mul_eq_zero.1 hd).resolve_right H1, h]; ring)
  have hgw : f + g * x = g * e⁻¹ * (d + e * x) := by field_simp; linear_combination hq1
  have hc0 : g * e⁻¹ ≠ 0 := mul_ne_zero H1 (inv_ne_zero he)
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (g * e⁻¹) ^ k1 * (d + e * x) ^ k1) k1 hw
      rfl (by rw [hgw, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := g * e⁻¹) (e := (k1 : 𝕜)) (r := (g * e⁻¹) ^ k1) k1 hc0 rfl rfl
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e * x) ^ k1) 1 k1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_one])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  exact ⟨⟨hp3.1, H5⟩, ⟨he, hp2.1⟩, by ring⟩

theorem rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule001TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := (-p) + -1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := (-p) + 1) (r := P.pow (d + e * x) (-p) * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨hp5.1, hp1.1⟩, hp6.1⟩, ⟨⟨⟨⟨H4, hp1.1⟩, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (mul_ne_zero (H1) (H2)) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule071TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H2)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq2
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p * (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp1.1, H5⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H3) (pow_ne_zero _ (H1))⟩, H1⟩, ?_⟩
  generalize P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : 2 * c * d + -1 * b * e = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule006LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.conditions rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.body rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.result rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H4 (by linear_combination h)
  have hn3 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hz1 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : (b * e - 2 * c * d) ^ (k1 - 2) = (b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c * d) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1 * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * ((b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c * d) ^ 2)⁻¹)) (k1 - 2) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz1, hz2])
  have hn4 : b * e - c * d ≠ 0 := fun h => H2 (by linear_combination -h)
  have hn5 : c * d + -1 * b * e ≠ 0 := fun h => hn4 (by linear_combination -h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d + -1 * b * e) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * (b * e - c * d) ^ k2) k2 (hn5)
      (by push_cast; ring) (by
      rw [show c * d + -1 * b * e = (-1 : 𝕜) * (b * e - c * d) by ring, mul_zpow])
  have hz3 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2 * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H3 1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + (k2 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2 * c⁻¹) (k1 + k2 - 1) (H3)
      (by push_cast; ring) (hz3)
  have hz4 : e ^ (k2 - 1) = e ^ k2 * e⁻¹ := zpow_eq_of_exponent_shift (n := k2) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜) + -1 * 1) (r := e ^ k2 * e⁻¹) (k2 - 1) (H1)
      (by push_cast; ring) (hz4)
  have hz5 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1 * (d + e * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz5)
  have hz6 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz7 : (b * e - 2 * c * d) ^ (k1 - 1) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d)⁻¹)) (k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz6, hz7])
  have hz8 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H1 (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := e) (e := -1 * (k2 : 𝕜)) (r := (e ^ k2)⁻¹) (-k2) (H1)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz9)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, and_true] at H8 ⊢
  have hn6 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn7 : c * d + -1 * b * e + -1 * c * e * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hn8 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (x ^ k2)⁻¹ ≠ 0 := by
    rw [show I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (x ^ k2)⁻¹ = (I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2) / ((x ^ k2)) by (generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; generalize x ^ k2 = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))) ((zpow_ne_zero k2 (L.pow.ne_zero _ _ H5)))
  have hn9 : c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = (c ^ k1 * c ^ k2 * e ^ k2 * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2) / (c * e) by (generalize e ^ k2 = X10 at *; generalize c ^ k2 = X9 at *; generalize c ^ k1 = X8 at *; generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H3)) ((zpow_ne_zero k2 H3))) ((zpow_ne_zero k2 H1))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))) (mul_ne_zero (H3) (H1))
  refine ⟨⟨⟨⟨⟨hp6.1, hp8.1⟩, ⟨⟨hp5.1, hp9.1⟩, hp10.1⟩, hp11.1⟩, hn7⟩, ⟨hr1, hp1.1, (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))⟩, hn8⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨⟨hp6.1, hp7.1⟩, hr1⟩, hn9⟩, hp6.1, mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H3)) ((zpow_ne_zero k2 H3))) (inv_ne_zero (H3))⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx2 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H3)
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx5 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hn10 : b * e - 2 * c * d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx6 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx7 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize x ^ k2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize (b * e - 2 * c * d) ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize (b * e - c * d) ^ k2 = X7 at *
  generalize c ^ k1 = X8 at *
  generalize c ^ k2 = X9 at *
  generalize e ^ k2 = X10 at *
  generalize eD1 : b * e - 2 * c * d = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : c * d + -1 * b * e + -1 * c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction_holds_real : rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction_holds_complex : rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1 * 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H3, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule047LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.conditions rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.body rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.result rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : d * g - e * f ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H4 (by linear_combination h)
  have hn4 : p * (2 * c * d + -1 * b * e) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show p * (2 * c * d + -1 * b * e) * (e * f + -1 * d * g) = (d * g - e * f) * p * (b * e - 2 * c * d) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (H1)) (hn3)
  refine ⟨⟨H5, H6⟩, ⟨⟨⟨hp1.1, H6⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn5 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : e * f + -1 * d * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * c * d + -1 * b * e = D2 at *
  generalize eD3 : e * f + -1 * d * g = D3 at *
  generalize eD4 : d + e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction_holds_real : rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction_holds_complex : rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H6 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz2 : (b * e - c * d + c * e * x) ^ (-k1 - 2) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : e ^ (2 * k1 + 4) = (e ^ k1) ^ 2 * e ^ 4 := zpow_eq_of_exponent_shift (n := k1) H1 2 4 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4) := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := ((-1) * 2 * (k1 : 𝕜) - 3) / 2) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4))) (-k1 - 2) H6
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * d ^ k2) k2 (mul_ne_zero (by norm_num) (H2))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow])
  have hz4 : e ^ (2 * k1 - k2 + 3) = (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 3 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H1 (-1) 2 3 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + -1 * (k2 : 𝕜) + 3) (r := (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 3) (2 * k1 - k2 + 3) (H1)
      (by push_cast; ring) (hz4)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn4 : -2 * c * d + b * e ≠ 0 := fun h => hn3 (by linear_combination h)
  have hz5 : (b * e - 2 * c * d) ^ (k1 + 2) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn3 1 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -2 * c * d + b * e) (e := (k1 : 𝕜) + 2) (r := (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2) (k1 + 2) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz5])
  have hz6 : e ^ (2 * k1 - k2 + 2) = (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H1 (-1) 2 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + -1 * (k2 : 𝕜) + 2) (r := (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 2) (2 * k1 - k2 + 2) (H1)
      (by push_cast; ring) (hz6)
  have hz7 : (b * e - 2 * c * d) ^ (-k1 - 1) = ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn3 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := -2 * c * d + b * e) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹) (-k1 - 1) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz7])
  have hp9 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜)) (r := e ^ k2) k2 (H1)
      (by push_cast; ring) (rfl)
  have hn5 : -1 * c * d + b * e + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz8 : (b * e - c * d + c * e * x) ^ (-k1 - 1) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := -1 * c * d + b * e + c * e * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e * x)⁻¹) (-k1 - 1) (hn5)
      (by push_cast; ring) (by
      rw [show -1 * c * d + b * e + c * e * x = (b * e - c * d + c * e * x) by ring, hz8])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  have hn7 : (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) ≠ 0 := by
    rw [show (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) = (b * e - 2 * c * d) ^ 2 * (b * e - 2 * c * d) ^ k1 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn3) ((zpow_ne_zero k1 hn3))) ((L.pow.ne_zero _ _ H5))
  refine ⟨⟨⟨⟨⟨hp4.1, hp8.1⟩, ⟨hp9.1, hp1.1⟩, hp10.1⟩, (L.pow.ne_zero _ _ H5)⟩, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, hp6.1, hn7⟩, hp7.1⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((e ^ k1) ^ 2 * e ^ 4 * ((-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * b * e - (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c * d + (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c * e * x - (b * e - 2 * c * d) ^ k1 * e ^ k2 * x ^ k2 * b * e + 2 * (b * e - 2 * c * d) ^ k1 * e ^ k2 * x ^ k2 * c * d)) / ((b * e - 2 * c * d) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * e ^ k2 * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d + e * x) ^ 2 * (b * e - 2 * c * d) * (b * e - c * d + c * e * x) ^ 2)) hs1 ?_
  have hx1 : (b * e - 2 * c * d) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  have hx2 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx4 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx5 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx6 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx7 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn9 : b * e - c * d + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize e ^ k2 = X8 at *
  generalize (b * e - 2 * c * d) ^ k1 = X9 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : b * e - 2 * c * d = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : b * e - c * d + c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule033XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H4 (by linear_combination h)
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn4 : c * (p + 1) * (2 * c * d + -1 * b * e) ≠ 0 := by
    rw [show c * (p + 1) * (2 * c * d + -1 * b * e) = (-1) * (b * e - 2 * c * d) * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)) (hn3)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : 2 * c * d + -1 * b * e = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3)) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : 2 * (p + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (p + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = 2 * (a * e ^ 2 - b * d * e + c * d ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  have hn3 : 2 * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = 2 * (a * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule048LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : (p + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show (p + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (b * e * g - c * d * g - c * e * f) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)
  refine ⟨⟨⟨hp1.1, H5⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule074TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.conditions rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.body rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.result rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g * x) ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hz1 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : (b * e - 2 * c * d) ^ (k1 - 2) = (b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c * d) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1 * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * ((b * e - 2 * c * d) ^ k1 * ((b * e - 2 * c * d) ^ 2)⁻¹)) (k1 - 2) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz1, hz2])
  have hn4 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H4 (by linear_combination h)
  have hn5 : c * (e * f + d * g) + -1 * b * e * g ≠ 0 := fun h => hn4 (by linear_combination -h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * (e * f + d * g) + -1 * b * e * g) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * (b * e * g - c * d * g - c * e * f) ^ k2) k2 (hn5)
      (by push_cast; ring) (by
      rw [show c * (e * f + d * g) + -1 * b * e * g = (-1 : 𝕜) * (b * e * g - c * d * g - c * e * f) by ring, mul_zpow])
  have hz3 : c ^ (k1 + k2 - 1) = c ^ k1 * c ^ k2 * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + (k2 : 𝕜) + -1 * 1) (r := c ^ k1 * c ^ k2 * c⁻¹) (k1 + k2 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : e ^ (k2 - 1) = e ^ k2 * e⁻¹ := zpow_eq_of_exponent_shift (n := k2) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜) + -1 * 1) (r := e ^ k2 * e⁻¹) (k2 - 1) (H1)
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (k2 - 2) = e ^ k2 * (e ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H1 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜) + -1 * 2) (r := e ^ k2 * (e ^ 2)⁻¹) (k2 - 2) (H1)
      (by push_cast; ring) (hz5)
  have hz6 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz7 : (b * e - 2 * c * d) ^ (k1 - 1) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := 2 * c * d + -1 * b * e) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d)⁻¹)) (k1 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show 2 * c * d + -1 * b * e = (-1 : 𝕜) * (b * e - 2 * c * d) by ring, mul_zpow, hz6, hz7])
  have hp10 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜)) (r := e ^ k2) k2 (H1)
      (by push_cast; ring) (rfl)
  have hz8 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜) + -1 * 1) (r := (d + e * x) ^ k1 * (d + e * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz8)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, and_true] at H8 ⊢
  have hn6 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn7 : c * d + -1 * b * e + -1 * c * e * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn9 : c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * e⁻¹) * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = (c ^ k1 * c ^ k2 * e ^ k2 * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2) / (c * e) by (generalize e ^ k2 = X10 at *; generalize c ^ k2 = X9 at *; generalize c ^ k1 = X8 at *; generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k2 H2))) ((zpow_ne_zero k2 H1))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))) (mul_ne_zero (H2) (H1))
  have hn10 : c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * (e ^ 2)⁻¹) ≠ 0 := by
    rw [show c ^ k1 * c ^ k2 * c⁻¹ * (e ^ k2 * (e ^ 2)⁻¹) = (c ^ k1 * c ^ k2 * e ^ k2) / (c * e ^ 2) by (generalize e ^ k2 = X10 at *; generalize c ^ k2 = X9 at *; generalize c ^ k1 = X8 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k2 H2))) ((zpow_ne_zero k2 H1))) (mul_ne_zero (H2) (pow_ne_zero _ H1))
  refine ⟨⟨⟨⟨⟨hp9.1, hp5.1⟩, ⟨⟨hp6.1, hp10.1⟩, hp11.1⟩, hp2.1⟩, hn7⟩, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, ⟨⟨hp6.1, hp7.1⟩, hr1⟩, hn9⟩, ⟨hp6.1, hp8.1⟩, hn10⟩, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx3 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx4 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hn11 : b * e - 2 * c * d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx5 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx6 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize (d + e * x) ^ k1 = X1 at *
  generalize (f + g * x) ^ k2 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize (b * e - 2 * c * d) ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize (b * e * g - c * d * g - c * e * f) ^ k2 = X7 at *
  generalize c ^ k1 = X8 at *
  generalize c ^ k2 = X9 at *
  generalize e ^ k2 = X10 at *
  generalize eD1 : b * e - 2 * c * d = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : c * d + -1 * b * e + -1 * c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction_holds_real : rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction_holds_complex : rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k1 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k1 - 1) H6 (by push_cast; ring)
  have hz1 : (d + e * x) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz2 : (b * e - c * d + c * e * x) ^ (-k1 - 2) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : e ^ (2 * k1 + 4) = (e ^ k1) ^ 2 * e ^ 4 := zpow_eq_of_exponent_shift (n := k1) H1 2 4 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ (-k1 - 2) = ((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4) := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * (-k1 - 2) = 2 * k1 + 4 by ring, hz1, hz2, hz3]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := ((-1) * 2 * (k1 : 𝕜) - 3) / 2) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (((d + e * x) ^ k1)⁻¹ * ((d + e * x) ^ 2)⁻¹ * (((b * e - c * d + c * e * x) ^ k1)⁻¹ * ((b * e - c * d + c * e * x) ^ 2)⁻¹) * ((e ^ k1) ^ 2 * e ^ 4))) (-k1 - 2) H6
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := (k2 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * d ^ k2) k2 (mul_ne_zero (by norm_num) (H2))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow])
  have hz4 : e ^ (2 * k1 - k2 + 3) = (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 3 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H1 (-1) 2 3 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + -1 * (k2 : 𝕜) + 3) (r := (e ^ k2)⁻¹ * (e ^ k1) ^ 2 * e ^ 3) (2 * k1 - k2 + 3) (H1)
      (by push_cast; ring) (hz4)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn4 : -2 * c * d + b * e ≠ 0 := fun h => hn3 (by linear_combination h)
  have hz5 : (b * e - 2 * c * d) ^ (k1 + 2) = (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn3 1 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -2 * c * d + b * e) (e := (k1 : 𝕜) + 2) (r := (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2) (k1 + 2) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz5])
  have hz6 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2 * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 2 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2) (r := (e ^ k1) ^ 2 * e ^ 2) (2 * k1 + 2) (H1)
      (by push_cast; ring) (hz6)
  have hz7 : (b * e - 2 * c * d) ^ (-k1 - 1) = ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn3 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := -2 * c * d + b * e) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - 2 * c * d) ^ k1)⁻¹ * (b * e - 2 * c * d)⁻¹) (-k1 - 1) (hn4)
      (by push_cast; ring) (by
      rw [show -2 * c * d + b * e = (b * e - 2 * c * d) by ring, hz7])
  have hz8 : e ^ (-k2) = (e ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H1 (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := e) (e := -1 * (k2 : 𝕜)) (r := (e ^ k2)⁻¹) (-k2) (H1)
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz9)
  have hn5 : -1 * c * d + b * e + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz10 : (b * e - c * d + c * e * x) ^ (-k1 - 1) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c * d + b * e + c * e * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (b * e - c * d + c * e * x)⁻¹) (-k1 - 1) (hn5)
      (by push_cast; ring) (by
      rw [show -1 * c * d + b * e + c * e * x = (b * e - c * d + c * e * x) by ring, hz10])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, and_true]
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hn6 : (x ^ k2)⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show (x ^ k2)⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = (I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2) / ((x ^ k2)) by (generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *; generalize x ^ k2 = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))) ((zpow_ne_zero k2 (L.pow.ne_zero _ _ H4)))
  have hn7 : (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) ≠ 0 := by
    rw [show (b * e - 2 * c * d) ^ k1 * (b * e - 2 * c * d) ^ 2 * (d + e * x) = (b * e - 2 * c * d) ^ 2 * (b * e - 2 * c * d) ^ k1 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn3) ((zpow_ne_zero k1 hn3))) ((L.pow.ne_zero _ _ H5))
  refine ⟨⟨⟨⟨⟨⟨⟨hp4.1, hp8.1⟩, hp9.1⟩, hp10.1⟩, hp11.1⟩, (L.pow.ne_zero _ _ H5)⟩, ⟨hp10.1, hr1⟩, hn6⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, hp6.1, hn7⟩, hp7.1⟩, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub (((e ^ k1) ^ 2 * e ^ 4 * ((-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * b * e - (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c * d + (-1 : 𝕜) ^ k2 * (b * e - c * d + c * e * x) ^ k1 * d ^ k2 * c * e * x - (b * e - 2 * c * d) ^ k1 * e ^ k2 * x ^ k2 * b * e + 2 * (b * e - 2 * c * d) ^ k1 * e ^ k2 * x ^ k2 * c * d)) / ((b * e - 2 * c * d) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * e ^ k2 * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d + e * x) ^ 2 * (b * e - 2 * c * d) * (b * e - c * d + c * e * x) ^ 2)) hs1 ?_
  have hx2 : (b * e - 2 * c * d) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  have hx3 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx4 : (d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx5 : e ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx6 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx7 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx8 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn9 : b * e - c * d + c * e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X3 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  generalize (-1 : 𝕜) ^ k2 = X6 at *
  generalize d ^ k2 = X7 at *
  generalize e ^ k2 = X8 at *
  generalize (b * e - 2 * c * d) ^ k1 = X9 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : b * e - 2 * c * d = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : b * e - c * d + c * e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : (2 * c * d + -1 * b * e) * (m + p + 1) ≠ 0 := by
    rw [show (2 * c * d + -1 * b * e) * (m + p + 1) = (-1) * (b * e - 2 * c * d) * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H1)
  have hn4 : e * (2 * c * d + -1 * b * e) * (m + p + 1) ≠ 0 := by
    rw [show e * (2 * c * d + -1 * b * e) * (m + p + 1) = (-1) * (b * e - 2 * c * d) * e * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H2)) (H1)
  refine ⟨⟨hp4.1, H5⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : 2 * c * d + -1 * b * e = D2 at *
  generalize eD3 : m + p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy.conditions rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy.body rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy.result rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H2, H3⟩ := hc
  have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero H2
  obtain rfl : f = b * g / (2 * c) := (eq_div_iff hc2).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 (1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 (0) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H4, hp1.1⟩, mul_ne_zero hc2 H3⟩, mul_ne_zero hc2 H3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := L.pow.ne_zero _ _ H4
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy_holds_real : rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy.HoldsForAllExponents .real := rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy_holds_complex : rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
