module

public import OSR.Rubi.C1.S1_1_2_10.Stated2
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialConstantTerm
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.2.10: more reductions with a polynomial -/

namespace OSR.Rubi.S1_1_2_10

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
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
  generalize env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have hK := coeff_zero hC (isPoly_square hf)
  dsimp only [Heads.coefficient] at hK
  obtain ⟨K, hKe⟩ : ∃ K, I.ext.fn "Pq" [(0 : 𝕜) ^ 2] = K := ⟨_, rfl⟩
  rw [hKe] at hK
  obtain ⟨p0, hp0⟩ := hf
  obtain ⟨q, hq, hv⟩ := quotient_square hQ (p := p0 - Polynomial.C K)
      (f := ⟨fun v => I.ext.fn "Pq" [v ^ 2] + -1 * K, fun _ => True⟩)
      (fun v => ⟨trivial, by rw [Polynomial.eval_sub, Polynomial.eval_C, ← (hp0 _).2]; ring⟩)
      (by change _ + -1 * K = 0; rw [hKe]; ring) (g := ⟨fun v => v ^ 2, fun _ => True⟩) fun v => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.coefficient] at hK hq hv hdf
  have hv1 : I.ext.fn "Pq" [x ^ 2] = q x * x ^ 2 + K := by linear_combination hv x
  have p1 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, hq, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv1, hdf, hK, hq, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, c1, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2) p = X0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 = Y0 at *
  field_simp
  subst eT0
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule4_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule4.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule4.heads]) _ rfl)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule4_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule4.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule4.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_2_10
