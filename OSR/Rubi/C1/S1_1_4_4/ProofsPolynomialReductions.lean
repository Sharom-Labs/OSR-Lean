module

public import OSR.Rubi.C1.S1_1_4_4.StatedPolynomialReductions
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

/-! # Rubi section 1.1.4.4: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_1_4_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_corrected_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule6_corrected.conditions rule6_corrected.body rule6_corrected.result rule6_corrected.integrals := by
  refine L.reduction (derivative% rule6_corrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩, ⟨n', rfl⟩⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨⟨H2, H3⟩, H4⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.int_pow (v := x) (e := (n' : 𝕜)) (r := (x) ^ (n')) (n') H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H4 H4n H4v
  have p2 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a * P.pow x j + b * (x) ^ (n')) (e := p + -1) (r := P.pow (a * P.pow x j + b * (x) ^ (n')) p * ((a * P.pow x j + b * (x) ^ (n')))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := j + -1) (r := P.pow (x) j * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.int_pow (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ (n') * ((x))⁻¹)) (n' + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := c * x) (e := m + (N : 𝕜) + -1 * (n' : 𝕜) + 1) (r := P.pow (c * x) m * ((c * x) ^ ((N : ℤ)) * ((c * x) ^ (n'))⁻¹ * (c * x))) (1) ((N : ℤ) + -(n') + (1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := c * x) (e := m + (N : 𝕜) + -1 * (n' : 𝕜) + 1 + -1) (r := P.pow (c * x) m * ((c * x) ^ ((N : ℤ)) * ((c * x) ^ (n'))⁻¹)) (1) ((N : ℤ) + -(n')) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a * P.pow x j + b * (x) ^ (n')) (e := p + 1) (r := P.pow (a * P.pow x j + b * (x) ^ (n')) p * (a * P.pow x j + b * (x) ^ (n'))) (1) ((1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a * P.pow x j + b * (x) ^ (n')) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * (x) ^ (n')) p) (1) ((0)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.int_pow (v := c) (e := (N : 𝕜) + -1 * (n' : 𝕜) + 1) (r := ((c) ^ ((N : ℤ)) * ((c) ^ (n'))⁻¹ * (c))) ((N : ℤ) + -(n') + (1)) H1l
      (by push_cast; ring) (by simp only [zpow_add₀ H1l, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.int_pow (v := x) (e := (N : 𝕜)) (r := (x) ^ ((N : ℤ))) ((N : ℤ)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.int_pow (v := x) (e := (N : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x))⁻¹)) ((N : ℤ) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.shift (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜) + j) (r := P.pow (x) j * ((x) ^ ((N : ℤ)) * ((x) ^ (n'))⁻¹)) (1) ((N : ℤ) + -(n')) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.shift (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜) + j + -1) (r := P.pow (x) j * ((x) ^ ((N : ℤ)) * ((x) ^ (n'))⁻¹ * ((x))⁻¹)) (1) ((N : ℤ) + -(n') + (-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow c x ((N : ℤ))
  have m1 := mul_zpow c x (n')
  have z0 := zpow_ne_zero (n') H2n
  have z1 := zpow_ne_zero ((N : ℤ)) H1l
  have z2 := zpow_ne_zero ((N : ℤ)) H2n
  have z3 := zpow_ne_zero (n') H1l
  simp only [hdf, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, m0, m1, z0, z1, z2, z3, H1, H4, H2, H3, H1v, H2v, H4v, H1n, H4n, H2n, H3n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * P.pow x j + b * (x) ^ (n')) p = X0 at *
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (x) j = X2 at *
  generalize (x) ^ (n') = Z0 at *
  generalize (c) ^ ((N : ℤ)) = Z1 at *
  generalize (x) ^ ((N : ℤ)) = Z2 at *
  generalize (c) ^ (n') = Z3 at *
  generalize I.ext.fn "Pq" [x] = Q at *
  generalize eT0 : a * P.pow x j + b * (x) ^ (n') = Y0 at *
  generalize eD0 : m + (N : 𝕜) + (n' : 𝕜) * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule6_corrected_v2fractional_real : CRule.HoldsFX rule6_corrected.heads rule6_corrected .real :=
  ⟨by simp [Supported, rule6_corrected.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule6_corrected_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule6_corrected.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule6_corrected.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule6_corrected.heads]) _ rfl)⟩

theorem rule6_corrected_v2fractional_complex : CRule.HoldsFX rule6_corrected.heads rule6_corrected .complex :=
  ⟨by simp [Supported, rule6_corrected.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule6_corrected_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule6_corrected.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule6_corrected.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule6_corrected.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_4_4
