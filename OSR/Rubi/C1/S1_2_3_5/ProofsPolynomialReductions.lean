module

public import OSR.Rubi.C1.S1_2_3_5.Stated3
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.5: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_2_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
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
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, rfl, c3, c4, c5, c6, c7⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨⟨H2, H3⟩, H4⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P3" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := x) (e := 2 * n) (r := (P.pow (x) n) ^ 2) (2) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H4 H4n H4v
  have p2 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + -1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p * ((a + b * P.pow x n + c * (P.pow (x) n) ^ 2))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := 2 * n + -1) (r := (P.pow (x) n) ^ 2 * ((x))⁻¹) (2) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + 1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p * (a + b * P.pow x n + c * (P.pow (x) n) ^ 2)) (1) ((1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p) (1) ((0)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv (P.pow x n), hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H4, H3, H1v, H4v, H1n, H4n, H3n, c1, c3, c4, c5, c6, c7, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize eT0 : a + b * P.pow x n + c * (P.pow (x) n) ^ 2 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule20_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule20_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

theorem rule21_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, rfl, c3, c4, c5, c6⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨⟨H2, H3⟩, H4⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := x) (e := 2 * n) (r := (P.pow (x) n) ^ 2) (2) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H4 H4n H4v
  have p2 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + -1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p * ((a + b * P.pow x n + c * (P.pow (x) n) ^ 2))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := 2 * n + -1) (r := (P.pow (x) n) ^ 2 * ((x))⁻¹) (2) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + 1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p * (a + b * P.pow x n + c * (P.pow (x) n) ^ 2)) (1) ((1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * P.pow x n + c * (P.pow (x) n) ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p) (1) ((0)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv (P.pow x n), hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H4, H3, H1v, H4v, H1n, H4n, H3n, c1, c3, c4, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n + c * (P.pow (x) n) ^ 2) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize eT0 : a + b * P.pow x n + c * (P.pow (x) n) ^ 2 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule21_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule21.heads]) _ rfl)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule21_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule21.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_3_5
