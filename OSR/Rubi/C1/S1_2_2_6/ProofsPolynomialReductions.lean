module

public import OSR.Rubi.C1.S1_2_2_6.Stated2
public import OSR.Toolkit.ConstantRemainder
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialCoefficients
public import OSR.Toolkit.PolynomialEvenDivision
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.6: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_2_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, c4, c5, c6⟩ := hc
  obtain ⟨k, rfl⟩ := even_natural LP c1 c2
  have hnn : ¬ 2 * (k : ℤ) < 0 := by omega
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_two_mul, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r2, hq, hr, hv⟩ := division_even hQ hR
      (f := ⟨fun v => v ^ (2 * (k : ℤ)) * I.ext.fn "Pq" [v ^ 2], fun _ => True⟩) (p := Polynomial.X ^ k * hf.choose)
      (fun v => ⟨trivial, by
        rw [Polynomial.eval_mul, ← (hf.choose_spec _).2, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
        norm_cast⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coeff_square hC (f := ⟨fun v => r + r2 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq hr hv hk hdf
  have hz : x ^ (2 * (k : ℤ)) = (x ^ (k : ℤ)) ^ 2 := by rw [zpow_mul', zpow_ofNat]
  have hvx : I.ext.fn "Pq" [x ^ 2] =
      (q x * (a + b * x ^ 2 + c * x ^ 4) + (r + r2 * x ^ 2)) * ((x ^ (k : ℤ)) ^ 2)⁻¹ := by
    rw [← hv x, hz]
    field_simp
  have p1 := L.int_pow (v := x) (e := 2 * (k : 𝕜)) (r := ((x) ^ ((k : ℤ))) ^ 2) ((2) * ((k : ℤ))) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v
  have p2 := L.int_pow (v := x) (e := 2 * (k : 𝕜) + -1) (r := (((x) ^ ((k : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((k : ℤ)) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((k : ℤ)) H1n
  simp only [hvx, hdf, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H2v, H1n, H2n, c1, c2, c4, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (x) ^ ((k : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule5_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule5.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule5.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule5.heads]) _ rfl)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule5_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule5.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule5.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule5.heads]) _ rfl)⟩

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.shift (v := d * x) (e := m + -1) (r := P.pow (d * x) m * ((d * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d * x) (e := m + 2 * (N : 𝕜) + -1 * 3) (r := P.pow (d * x) m * (((d * x) ^ ((N : ℤ))) ^ 2 * (((d * x)) ^ 3)⁻¹)) (1) ((2) * ((N : ℤ)) + (-3)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (d * x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d * x) (e := m + 2 * (N : 𝕜) + -1 * 3 + -1) (r := P.pow (d * x) m * (((d * x) ^ ((N : ℤ))) ^ 2 * (((d * x)) ^ 4)⁻¹)) (1) ((2) * ((N : ℤ)) + (-4)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (d * x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := d) (e := 2 * (N : 𝕜) + -1 * 3) (r := (((d) ^ ((N : ℤ))) ^ 2 * (((d)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) H1l
      (by push_cast; ring) (by simp only [zpow_add₀ H1l, zpow_mul' (d) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.int_pow (v := x) (e := 2 * (N : 𝕜)) (r := ((x) ^ ((N : ℤ))) ^ 2) ((2) * ((N : ℤ))) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.int_pow (v := x) (e := 2 * (N : 𝕜) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((N : ℤ)) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.int_pow (v := x) (e := 2 * ((N : 𝕜) + -1 * 2)) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 4)⁻¹)) ((2) * ((N : ℤ)) + (-4)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.int_pow (v := x) (e := 2 * ((N : 𝕜) + -1 * 2) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 5)⁻¹)) ((2) * ((N : ℤ)) + (-5)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.int_pow (v := x) (e := 2 * ((N : 𝕜) + -1 * 1)) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 2)⁻¹)) ((2) * ((N : ℤ)) + (-2)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.int_pow (v := x) (e := 2 * ((N : 𝕜) + -1 * 1) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow d x ((N : ℤ))
  have z0 := zpow_ne_zero ((N : ℤ)) H1l
  have z1 := zpow_ne_zero ((N : ℤ)) H1r
  simp only [hdf, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, m0, z0, z1, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d * x) m = X0 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize (d) ^ ((N : ℤ)) = Z0 at *
  generalize (x) ^ ((N : ℤ)) = Z1 at *
  generalize I.ext.fn "Px" [x ^ 2] = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : m + 4 * p + 2 * (N : 𝕜) + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule7_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule7.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule7.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule7.heads]) _ rfl)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule7_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule7.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule7.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule7.heads]) _ rfl)⟩

theorem listRule7_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" listRule7.conditions listRule7.body listRule7.result listRule7.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% listRule7) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, c4, c5, c6⟩ := hc
  obtain ⟨k, rfl⟩ := even_natural LP c1 c2
  have hnn : ¬ 2 * (k : ℤ) < 0 := by omega
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_two_mul, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r2, hq, hr, hv⟩ := division_even hQ hR
      (f := ⟨fun v => v ^ (2 * (k : ℤ)) * I.ext.fn "Pq" [v ^ 2], fun _ => True⟩) (p := Polynomial.X ^ k * hf.choose)
      (fun v => ⟨trivial, by
        rw [Polynomial.eval_mul, ← (hf.choose_spec _).2, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
        norm_cast⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coeff_square hC (f := ⟨fun v => r + r2 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq hr hv hk hdf
  have hz : x ^ (2 * (k : ℤ)) = (x ^ (k : ℤ)) ^ 2 := by rw [zpow_mul', zpow_ofNat]
  have hvx : I.ext.fn "Pq" [x ^ 2] =
      (q x * (a + b * x ^ 2 + c * x ^ 4) + (r + r2 * x ^ 2)) * ((x ^ (k : ℤ)) ^ 2)⁻¹ := by
    rw [← hv x, hz]
    field_simp
  have p1 := L.int_pow (v := x) (e := 2 * (k : 𝕜)) (r := ((x) ^ ((k : ℤ))) ^ 2) ((2) * ((k : ℤ))) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v
  have p2 := L.int_pow (v := x) (e := 2 * (k : 𝕜) + -1) (r := (((x) ^ ((k : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((k : ℤ)) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((k : ℤ)) H1n
  simp only [hvx, hdf, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H2v, H1n, H2n, c1, c2, c4, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (x) ^ ((k : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem listRule7_v2fractional_real : CRule.HoldsFX listRule7.heads listRule7 .real :=
  ⟨by simp [Supported, listRule7.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => listRule7_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [listRule7.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [listRule7.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [listRule7.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule7.heads]) _ rfl)
      (hE Heads.exponent (by simp [listRule7.heads]) _ rfl)⟩

theorem listRule7_v2fractional_complex : CRule.HoldsFX listRule7.heads listRule7 .complex :=
  ⟨by simp [Supported, listRule7.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => listRule7_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [listRule7.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [listRule7.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [listRule7.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule7.heads]) _ rfl)
      (hE Heads.exponent (by simp [listRule7.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_2_6
