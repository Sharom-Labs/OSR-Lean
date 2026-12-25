module

public import OSR.Rubi.C1.S1_2_3_5.Stated3
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialDerivative
public import OSR.Toolkit.PolynomialEvenDivision
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.5: reductions that lower the degree of a polynomial -/

namespace OSR.Rubi.S1_2_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule15.conditions (away rule15.body rule15.excluded) rule15.result rule15.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, away, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, rfl, c5, ⟨⟨_, e0⟩, c6⟩⟩ := hc
  obtain ⟨n', rfl⟩ := natural LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨⟨H1, hf0⟩, ⟨⟨H2, H3⟩, H4⟩⟩, hx0⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, true_and] at e0 c6
  have hfn := isPoly_pow hf n'
  dsimp only at hfn
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hfn e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c6
  have p1 := L.int_pow (v := x) (e := (n' : 𝕜)) (r := (x) ^ ((n' : ℤ))) ((n' : ℤ)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H3 H3n H3v H4 H4n H4v
  have p2 := L.int_pow (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ ((n' : ℤ))) ^ 2) ((2) * ((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H4 H4n H4v
  have p3 := L.int_pow (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ ((n' : ℤ)) * ((x))⁻¹)) ((n' : ℤ) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + -1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p * ((a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.int_pow (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ ((n' : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((n' : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹ * (x))) ((N : ℤ) + (-2) * ((n' : ℤ)) + (1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1 + -1) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + 1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p * (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2)) (1) ((1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p) (1) ((0)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.int_pow (v := x) (e := (N : 𝕜)) (r := (x) ^ ((N : ℤ))) ((N : ℤ)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.int_pow (v := x) (e := (N : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x))⁻¹)) ((N : ℤ) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜)) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹ * ((x))⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜)) (r := ((x) ^ ((N : ℤ)) * ((x) ^ ((n' : ℤ)))⁻¹)) ((N : ℤ) + -((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x) ^ ((n' : ℤ)))⁻¹ * ((x))⁻¹)) ((N : ℤ) + -((n' : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) hx0
  have z1 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, z0, z1, H1, H4, H3, H4v, H1n, H4n, H3n, c1, c2, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p = X0 at *
  generalize (x) ^ ((n' : ℤ)) = Z0 at *
  generalize (x) ^ ((N : ℤ)) = Z1 at *
  generalize eT0 : a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + 2 * (n' : 𝕜) * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule15_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule15.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule15.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule15.heads]) _ rfl)⟩⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule15_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule15.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule15.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule15.heads]) _ rfl)⟩⟩

end OSR.Rubi.S1_2_3_5
