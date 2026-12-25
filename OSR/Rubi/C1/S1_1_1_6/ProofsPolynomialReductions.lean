module

public import OSR.Rubi.C1.S1_1_1_6.Stated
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

/-! # Rubi section 1.1.1.6: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_1_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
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
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have H3n := L.pow.ne_zero _ _ H3
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := division_linear hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq hr hv hdf
  have p1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * ((a + b * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * ((e + f * x))) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := e + f * x) (e := p + -1) (r := P.pow (e + f * x) p * ((e + f * x)⁻¹)) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, p7, p8, p9, H1, H2, H3, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1, P.pow (e + f * x) p = X2 at *
  generalize q x = Q at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : b * e + -1 * a * f = D2 at *
  field_simp
  subst eD0 eD1 eD2
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule5_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule5.heads]) _ rfl)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule5_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule5.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule5.heads]) _ rfl)⟩

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have H3n := L.pow.ne_zero _ _ H3
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := division_linear hQ hR hf (a) (b)
      (g := ⟨fun v => a + b * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hq hr hv hdf
  have p1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * ((a + b * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * ((e + f * x))) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := e + f * x) (e := p + -1) (r := P.pow (e + f * x) p * ((e + f * x)⁻¹)) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, p7, p8, p9, H1, H2, H3, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1, P.pow (e + f * x) p = X2 at *
  generalize q x = Q at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : b * e + -1 * a * f = D2 at *
  field_simp
  subst eD0 eD1 eD2
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule6_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule6.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule6.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule6.heads]) _ rfl)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule6_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule6.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule6.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule6.heads]) _ rfl)⟩

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, ⟨⟨_, e0⟩, c4⟩⟩ := hc
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have H3n := L.pow.ne_zero _ _ H3
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c4
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.coefficient] at hdf
  have p1 := L.shift (v := a + b * x) (e := m + (N : 𝕜) + -1 * 1) (r := P.pow (a + b * x) m * ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x) (e := m + (N : 𝕜) + -1 * 1 + -1) (r := P.pow (a + b * x) m * ((a + b * x) ^ (N : ℤ) * ((a + b * x) ^ 2)⁻¹)) (1) ((N : ℤ) + (-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * ((c + d * x))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * ((e + f * x))) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := b) (e := (N : 𝕜) + -1 * 1) (r := ((b) ^ (N : ℤ) * (b)⁻¹)) ((N : ℤ) + (-1)) c3
      (by push_cast; ring) (by simp only [zpow_add₀ c3 (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.int_pow (v := b) (e := (N : 𝕜)) (r := ((b) ^ (N : ℤ))) ((N : ℤ) + (0)) c3
      (by push_cast; ring) (by simp only [zpow_add₀ c3 (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x) m * ((a + b * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.shift (v := e + f * x) (e := p + -1) (r := P.pow (e + f * x) p * ((e + f * x)⁻¹)) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.int_pow (v := a + b * x) (e := (N : 𝕜)) (r := ((a + b * x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.int_pow (v := a + b * x) (e := (N : 𝕜) + -1) (r := ((a + b * x) ^ (N : ℤ) * (a + b * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.int_pow (v := a + b * x) (e := (N : 𝕜) + -1 * 2) (r := ((a + b * x) ^ (N : ℤ) * ((a + b * x) ^ 2)⁻¹)) ((N : ℤ) + (-2)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.int_pow (v := a + b * x) (e := (N : 𝕜) + -1 * 2 + -1) (r := ((a + b * x) ^ (N : ℤ) * ((a + b * x) ^ 3)⁻¹)) ((N : ℤ) + (-3)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-3), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (N : ℤ) H1n
  have z1 := zpow_ne_zero (N : ℤ) c3
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, z0, z1, H1, H2, H3, c1, c2, c3, c4, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (a + b * x) m = X0, P.pow (c + d * x) n = X1, P.pow (e + f * x) p = X2 at *
  generalize (a + b * x) ^ (N : ℤ) = Z0, (b) ^ (N : ℤ) = Z1, I.ext.fn "Px" [x] = Q at *
  generalize eD0 : P.pow b ((N : 𝕜) + -1 * 1) = D0 at *
  generalize eD1 : m + n + p + (N : 𝕜) + 1 = D1 at *
  generalize eD2 : P.pow b (N : 𝕜) = D2 at *
  field_simp
  subst eD0 eD1 eD2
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

end OSR.Rubi.S1_1_1_6
