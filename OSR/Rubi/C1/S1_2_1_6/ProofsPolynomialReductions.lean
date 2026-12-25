module

public import OSR.Rubi.C1.S1_2_1_6.Stated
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

/-! # Rubi section 1.2.1.6: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_2_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hf (a) (b) (c)
      (g := ⟨fun v => a + b * v + c * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq hr hv hk hdf
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, hk, p1, p2, p3, H1, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize q x = Q at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule4_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule4.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule4.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule4.heads]) _ rfl)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule4_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule4.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule4.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule4.heads]) _ rfl)⟩

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule5.conditions (away rule5.body rule5.excluded) rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, away, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, ⟨⟨_, e0⟩, c2⟩⟩ := hc
  obtain ⟨⟨hf0, H1⟩, hx0⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c2
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 1) (r := ((x) ^ ((N : ℤ)) * ((x))⁻¹)) ((N : ℤ) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 1 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 2)⁻¹)) ((N : ℤ) + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 2) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 2)⁻¹)) ((N : ℤ) + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 2 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 3)⁻¹)) ((N : ℤ) + (-3)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.int_pow (v := x) (e := (N : 𝕜)) (r := (x) ^ ((N : ℤ))) ((N : ℤ)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.int_pow (v := x) (e := (N : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x))⁻¹)) ((N : ℤ) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, z0, H1, H1v, H1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Pq" [x] = Q at *
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + 2 * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule5_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule5.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule5.heads]) _ rfl)⟩⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule5_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule5.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule5.heads]) _ rfl)⟩⟩

end OSR.Rubi.S1_2_1_6
