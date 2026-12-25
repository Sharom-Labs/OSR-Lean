module

public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.4: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_2_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P)
 :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, c2, c3, c4, c5, ⟨n', rfl⟩, ⟨p', rfl⟩⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩⟩, ⟨⟨H4, H5⟩, H6⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H6n := L.pow.ne_zero _ _ H6
  have H6v := L.pow_ne H6
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have p1 := L.int_pow (v := x) (e := (n' : 𝕜)) (r := (x) ^ (n')) (n') H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v H5 H5n H5v H6 H6n H6v
  have p2 := L.int_pow (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ (n')) ^ 2) ((2) * (n')) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H6 H6n H6v
  have p3 := L.int_pow (v := a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜)) (r := (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) ^ (p')) (p') H6n
      (by push_cast; ring) (by simp only [zpow_add₀ H6n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p3.1, p3.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H5 H5n H5v
  have p4 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * (x) ^ (n')) (e := q + -1) (r := P.pow (d + e * (x) ^ (n')) q * ((d + e * (x) ^ (n')))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.int_pow (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ (n') * ((x))⁻¹)) (n' + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜) + -1) (r := ((a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) ^ (p') * ((a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2))⁻¹)) (p' + (-1)) H6n
      (by push_cast; ring) (by simp only [zpow_add₀ H6n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ (n')) ^ 2 * ((x))⁻¹)) ((2) * (n') + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.int_pow (v := c) (e := (p' : 𝕜)) (r := (c) ^ (p')) (p') c5
      (by push_cast; ring) (by simp only [zpow_add₀ c5, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1) (r := P.pow (f * x) m * (((f * x) ^ (n' * p')) ^ 2 * ((f * x) ^ (n'))⁻¹ * (f * x))) (1) ((2) * (n' * p') + -(n') + (1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (f * x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.shift (v := f * x) (e := m + 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1 + -1) (r := P.pow (f * x) m * (((f * x) ^ (n' * p')) ^ 2 * ((f * x) ^ (n'))⁻¹)) (1) ((2) * (n' * p') + -(n')) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (f * x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1) (r := P.pow (d + e * (x) ^ (n')) q * (d + e * (x) ^ (n'))) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1 + -1) (r := P.pow (d + e * (x) ^ (n')) q) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.int_pow (v := f) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1) (r := (((f) ^ (n' * p')) ^ 2 * ((f) ^ (n'))⁻¹ * (f))) ((2) * (n' * p') + -(n') + (1)) H1l
      (by push_cast; ring) (by simp only [zpow_add₀ H1l, zpow_mul' (f) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜)) (r := ((x) ^ (n' * p')) ^ 2) ((2) * (n' * p')) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x))⁻¹)) ((2) * (n' * p') + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p17 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜)) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹)) ((2) * (n' * p') + -(n')) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p18 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹ * ((x))⁻¹)) ((2) * (n' * p') + -(n') + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have m0 := mul_zpow f x (n' * p')
  have m1 := mul_zpow f x (n')
  have z0 := zpow_ne_zero (n') H1r
  have z1 := zpow_ne_zero (p') H6n
  have z2 := zpow_ne_zero (p') c5
  have z3 := zpow_ne_zero (n' * p') H1l
  have z4 := zpow_ne_zero (n' * p') H1r
  have z5 := zpow_ne_zero (n') H1l
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, m0, m1, z0, z1, z2, z3, z4, z5, H1, H3, H2, H6, H5, H1v, H3v, H1n, H3n, H2n, H6n, H5n, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * (x) ^ (n')) q = X0 at *
  generalize P.pow (f * x) m = X1 at *
  generalize (x) ^ (n') = Z0 at *
  generalize (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) ^ (p') = Z1 at *
  generalize (c) ^ (p') = Z2 at *
  generalize (f) ^ (n' * p') = Z3 at *
  generalize (x) ^ (n' * p') = Z4 at *
  generalize (f) ^ (n') = Z5 at *
  generalize eT0 : d + e * (x) ^ (n') = Y0 at *
  generalize eD0 : m + 2 * (n' : 𝕜) * (p' : 𝕜) + (n' : 𝕜) * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule19_fractional_real : CRule.HoldsF rule19 .real :=
  rule19_reduction Laws.real

theorem rule19_fractional_complex : CRule.HoldsF rule19 .complex :=
  rule19_reduction Laws.complex

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P)
 :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, c2, c3, c4, c5, ⟨n', rfl⟩, ⟨p', rfl⟩⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩⟩, ⟨H4, H5⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have p1 := L.int_pow (v := x) (e := (n' : 𝕜)) (r := (x) ^ (n')) (n') H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v H4 H4n H4v H5 H5n H5v
  have p2 := L.int_pow (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ (n')) ^ 2) ((2) * (n')) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H5 H5n H5v
  have p3 := L.int_pow (v := a + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜)) (r := (a + c * ((x) ^ (n')) ^ 2) ^ (p')) (p') H5n
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p3.1, p3.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v H4 H4n H4v
  have p4 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * (x) ^ (n')) (e := q + -1) (r := P.pow (d + e * (x) ^ (n')) q * ((d + e * (x) ^ (n')))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.int_pow (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ (n') * ((x))⁻¹)) (n' + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := a + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜) + -1) (r := ((a + c * ((x) ^ (n')) ^ 2) ^ (p') * ((a + c * ((x) ^ (n')) ^ 2))⁻¹)) (p' + (-1)) H5n
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ (n')) ^ 2 * ((x))⁻¹)) ((2) * (n') + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.int_pow (v := c) (e := (p' : 𝕜)) (r := (c) ^ (p')) (p') c5
      (by push_cast; ring) (by simp only [zpow_add₀ c5, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1) (r := P.pow (f * x) m * (((f * x) ^ (n' * p')) ^ 2 * ((f * x) ^ (n'))⁻¹ * (f * x))) (1) ((2) * (n' * p') + -(n') + (1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (f * x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.shift (v := f * x) (e := m + 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1 + -1) (r := P.pow (f * x) m * (((f * x) ^ (n' * p')) ^ 2 * ((f * x) ^ (n'))⁻¹)) (1) ((2) * (n' * p') + -(n')) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (f * x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1) (r := P.pow (d + e * (x) ^ (n')) q * (d + e * (x) ^ (n'))) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1 + -1) (r := P.pow (d + e * (x) ^ (n')) q) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.int_pow (v := f) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1) (r := (((f) ^ (n' * p')) ^ 2 * ((f) ^ (n'))⁻¹ * (f))) ((2) * (n' * p') + -(n') + (1)) H1l
      (by push_cast; ring) (by simp only [zpow_add₀ H1l, zpow_mul' (f) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜)) (r := ((x) ^ (n' * p')) ^ 2) ((2) * (n' * p')) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x))⁻¹)) ((2) * (n' * p') + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p17 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜)) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹)) ((2) * (n' * p') + -(n')) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p18 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹ * ((x))⁻¹)) ((2) * (n' * p') + -(n') + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have m0 := mul_zpow f x (n' * p')
  have m1 := mul_zpow f x (n')
  have z0 := zpow_ne_zero (n') H1r
  have z1 := zpow_ne_zero (p') H5n
  have z2 := zpow_ne_zero (p') c5
  have z3 := zpow_ne_zero (n' * p') H1l
  have z4 := zpow_ne_zero (n' * p') H1r
  have z5 := zpow_ne_zero (n') H1l
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, m0, m1, z0, z1, z2, z3, z4, z5, H1, H3, H2, H5, H4, H1v, H3v, H1n, H3n, H2n, H5n, H4n, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * (x) ^ (n')) q = X0 at *
  generalize P.pow (f * x) m = X1 at *
  generalize (x) ^ (n') = Z0 at *
  generalize (a + c * ((x) ^ (n')) ^ 2) ^ (p') = Z1 at *
  generalize (c) ^ (p') = Z2 at *
  generalize (f) ^ (n' * p') = Z3 at *
  generalize (x) ^ (n' * p') = Z4 at *
  generalize (f) ^ (n') = Z5 at *
  generalize eT0 : d + e * (x) ^ (n') = Y0 at *
  generalize eD0 : m + 2 * (n' : 𝕜) * (p' : 𝕜) + (n' : 𝕜) * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule20_fractional_real : CRule.HoldsF rule20 .real :=
  rule20_reduction Laws.real

theorem rule20_fractional_complex : CRule.HoldsF rule20 .complex :=
  rule20_reduction Laws.complex

end OSR.Rubi.S1_2_3_4
