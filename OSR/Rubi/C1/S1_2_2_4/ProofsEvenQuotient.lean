module

public import OSR.Rubi.C1.S1_2_2_4.Stated2
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialEvenDivision
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.4: reductions with a quotient of polynomials in x² -/

namespace OSR.Rubi.S1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule103_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule103.conditions rule103.body rule103.result rule103.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule103) rfl (by decide) fun env hc x hF => ?_
  simp only [rule103, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
  obtain ⟨q', rfl⟩ := natural LP c1 c2
  have hnq : ¬ (q' : ℤ) < 0 := by omega
  obtain ⟨k, rfl⟩ := even_natural LP c3 c4
  have hnn : ¬ 2 * (k : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnq, false_imp_iff, forall_const, exists_const, true_and, and_true]
  simp only [toInt_two_mul, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, r02, hq0, hr0, hv0⟩ := division_even hQ hR
      (f := ⟨fun v => v ^ (2 * (k : ℤ)) * (d + e * v ^ 2) ^ (q' : ℤ), fun _ => True⟩) (p := Polynomial.X ^ k * (Polynomial.C d + Polynomial.C e * Polynomial.X ^ 1) ^ q')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast, zpow_mul, zpow_ofNat]; ring⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H3n⟩
  have hk0 := coeff_square hC (f := ⟨fun v => r0 + r02 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq0 hr0 hv0 hk0
  have hvx := hv0 x
  rw [zpow_mul', zpow_ofNat] at hvx
  have p1 := L.int_pow (v := d + e * x ^ 2) (e := (q' : 𝕜)) (r := (d + e * x ^ 2) ^ ((q' : ℤ))) ((q' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.int_pow (v := x) (e := 2 * (k : 𝕜)) (r := ((x) ^ ((k : ℤ))) ^ 2) ((2) * ((k : ℤ))) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H2 H2n H2v H3 H3n H3v
  have p3 := L.int_pow (v := x) (e := 2 * (k : 𝕜) + -1) (r := (((x) ^ ((k : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((k : ℤ)) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := d + e * x ^ 2) (e := (q' : 𝕜) + -1) (r := ((d + e * x ^ 2) ^ ((q' : ℤ)) * ((d + e * x ^ 2))⁻¹)) ((q' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((q' : ℤ)) H2n
  have z1 := zpow_ne_zero ((k : ℤ)) H1n
  simp only [and_self, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, z0, z1, H1, H2, H3, H3v, H1n, H2n, H3n, c1, c2, c3, c4, c5, c6, c7, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (d + e * x ^ 2) ^ ((q' : ℤ)) = Z0 at *
  generalize (x) ^ ((k : ℤ)) = Z1 at *
  generalize q0 x = Q0 at *
  obtain ⟨S, hS⟩ : ∃ S, S = b ^ 2 + -1 * 4 * a * c := ⟨_, rfl⟩
  simp only [← hS] at c7 ⊢
  have c7n : S ≠ 0 := c7
  field_simp
  simp only [hS]
  first
    | linear_combination (-(2 * a * (p + 1) * (b ^ 2 - 4 * a * c))) * hvx
    | linear_combination (-(2 * a * (p + 1))) * hvx
    | linear_combination (-(b ^ 2 - 4 * a * c)) * hvx
    | linear_combination (-1 : 𝕜) * hvx
    | linear_combination (-(2 * a * (p + 1) * (b ^ 2 - 4 * a * c) ^ 2)) * hvx

theorem rule103_v2fractional_real : CRule.HoldsFX rule103.heads rule103 .real :=
  ⟨by simp [Supported, rule103.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule103_reduction (PolyLaws.realWith E)
      (hE Heads.polynomialQuotient (by simp [rule103.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule103.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule103.heads]) _ rfl)⟩

theorem rule103_v2fractional_complex : CRule.HoldsFX rule103.heads rule103 .complex :=
  ⟨by simp [Supported, rule103.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule103_reduction (PolyLaws.complexWith E)
      (hE Heads.polynomialQuotient (by simp [rule103.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule103.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule103.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_2_4
