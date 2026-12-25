module

public import OSR.Rubi.C1.S1_2_2_4.Stated2
public import OSR.Rubi.C1.S1_2_2_4.Stated3
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.4: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule104_reduction [CharZero 𝕜] (L : Laws I P)
 :
    AntiderivRecHoldsF I P "x" rule104.conditions rule104.body rule104.result rule104.integrals := by
  refine L.reduction (derivative% rule104) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ t, CondF I P env (.defined t) = DefinedF I P env t := fun _ => rfl
  simp only [rule104, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hm : "x" ∉ (Expr.args [.var "m", .var "d", .var "e", .var "q", .var "a", .var "b", .var "c", .var "p"]).varList := by decide
  have p1 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := -1 * m) (r := (P.pow (x) m)⁻¹) (-1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := x) (e := -1 * m + -1) (r := (P.pow (x) m)⁻¹ * ((x))⁻¹) (-1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := x) (e := 2 + -1 * m) (r := (P.pow (x) m)⁻¹ * ((x)) ^ 2) (-1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := x) (e := 2 + -1 * m + -1) (r := (P.pow (x) m)⁻¹ * (x)) (-1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, H1, H2, H3, H1v, H2v, H3v, H1n, H2n, H3n, hm, false_imp_iff, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X2 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eT1 : a + b * x ^ 2 + c * x ^ 4 = Y1 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rule104_v2fractional_real : CRule.HoldsFX rule104.heads rule104 .real :=
  ⟨by simp [Supported, rule104.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule104_reduction (Laws.realWith E)⟩

theorem rule104_v2fractional_complex : CRule.HoldsFX rule104.heads rule104 .complex :=
  ⟨by simp [Supported, rule104.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule104_reduction (Laws.complexWith E)⟩

theorem rule17_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := natural LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_even_linear hQ hR
      (f := ⟨fun v => (a + b * v ^ 2 + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩) (p := (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 1 + Polynomial.C c * Polynomial.X ^ 2) ^ p')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]; ring⟩) (d) (e)
      (g := ⟨fun v => d + e * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk0 := coeff_square hC (f := ⟨fun v => r0, fun _ => True⟩) (r0 := r0) (r2 := 0) fun _ => ⟨trivial, by ring⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq0 hr0 hv0 hk0
  have p1 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) * ((a + b * x ^ 2 + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + -1 * 1 + -1) (r := P.pow (f * x) m * (((f * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule17_reduction (PolyLaws.realWith E)
      (hE Heads.polynomialQuotient (by simp [rule17.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule17.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule17.heads]) _ rfl)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule17_reduction (PolyLaws.complexWith E)
      (hE Heads.polynomialQuotient (by simp [rule17.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule17.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule17.heads]) _ rfl)⟩

theorem rule18_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := natural LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_even_linear hQ hR
      (f := ⟨fun v => (a + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩) (p := (Polynomial.C a + Polynomial.C c * Polynomial.X ^ 2) ^ p')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]; ring⟩) (d) (e)
      (g := ⟨fun v => d + e * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk0 := coeff_square hC (f := ⟨fun v => r0, fun _ => True⟩) (r0 := r0) (r2 := 0) fun _ => ⟨trivial, by ring⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq0 hr0 hv0 hk0
  have p1 := L.int_pow (v := a + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := a + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 4) ^ ((p' : ℤ)) * ((a + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + -1 * 1 + -1) (r := P.pow (f * x) m * (((f * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule18_reduction (PolyLaws.realWith E)
      (hE Heads.polynomialQuotient (by simp [rule18.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule18.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule18.heads]) _ rfl)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule18_reduction (PolyLaws.complexWith E)
      (hE Heads.polynomialQuotient (by simp [rule18.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule18.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule18.heads]) _ rfl)⟩

theorem rule19_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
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
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := natural LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf0n : Heads.IsPoly (⟨fun v => (a + b * v ^ 2 + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩ : PFun 𝕜) :=
    ⟨(Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X ^ 4) ^ p', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_linear hQ hR hf0n (0) (f)
      (g := ⟨fun v => f * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq0 hr0 hv0
  have p1 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) * ((a + b * x ^ 2 + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * ((f * x)) ^ 2) (1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + 2 + -1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : m + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule19_reduction (PolyLaws.realWith E)
      (hE Heads.polynomialQuotient (by simp [rule19.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule19.heads]) _ rfl)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule19_reduction (PolyLaws.complexWith E)
      (hE Heads.polynomialQuotient (by simp [rule19.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule19.heads]) _ rfl)⟩

theorem rule20_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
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
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := natural LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf0n : Heads.IsPoly (⟨fun v => (a + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩ : PFun 𝕜) :=
    ⟨(Polynomial.C a + Polynomial.C c * Polynomial.X ^ 4) ^ p', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_linear hQ hR hf0n (0) (f)
      (g := ⟨fun v => f * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq0 hr0 hv0
  have p1 := L.int_pow (v := a + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := a + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 4) ^ ((p' : ℤ)) * ((a + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * ((f * x)) ^ 2) (1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + 2 + -1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : m + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule20_reduction (PolyLaws.realWith E)
      (hE Heads.polynomialQuotient (by simp [rule20.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule20.heads]) _ rfl)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule20_reduction (PolyLaws.complexWith E)
      (hE Heads.polynomialQuotient (by simp [rule20.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule20.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_2_4
