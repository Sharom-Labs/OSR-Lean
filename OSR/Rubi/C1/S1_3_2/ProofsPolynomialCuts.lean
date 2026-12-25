module

public import OSR.Rubi.C1.S1_3_2.Stated2
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.2: polynomials whose factors have powers -/

namespace OSR.Rubi.S1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule1])
    (by simp [Supported, rule1.heads, Heads.polyQ, Heads.coefficient, Heads.exponent]) fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  have hP := hE Heads.polyQ (by simp [rule1.heads]) _ rfl
  have hC := hE Heads.coefficient (by simp [rule1.heads]) _ rfl
  have hX := hE Heads.exponent (by simp [rule1.heads]) _ rfl
  simp only [rule1, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨hk, K, hK⟩, ⟨⟨_, e0⟩, c1⟩, c2, c4⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.complex.withExt E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, k4, hk0, hk1, hk2, hk3, hk4, hv⟩ := coefficients_four hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hk4 hv
  simp only [hk0, hk1, hk2, hk3, hk4, true_and, and_true, and_self] at c2 c4 hF ⊢
  simp only [hdf, exists_const, true_and, and_true, and_self] at c2 c4 hF ⊢
  have hU : ∀ v, (Interp.complex.withExt E).ext.fn "Px" [v] = v * (k1 + k2 * v + k3 * v ^ 2 + k4 * v ^ 3) := fun v => by
    rw [hv v, c4]; ring
  obtain ⟨u0, H1⟩ := hF.self_of_nhds
  generalize hq : p + -1 * (Interp.complex.withExt E).ext.fn "k" [p] = q at *
  have he : q = p + -1 * (K : ℂ) := by rw [← hq, hK]
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨.of_forall fun v => trivial, (Varies.var t).congr fun v => by simp only [val, Function.update_self]⟩
    · refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C k4 * X ^ 3 + C k3 * X ^ 2 + C k2 * X + C k1) (by rw [natDegree_cubic c2]; decide) t).congr fun v => ?_⟩
      all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
      all_goals simp only [hk0, hk1, hk2, hk3, hk4, and_true, true_and]
      all_goals try simp only [hdf, exists_const, and_self]
      try (simp <;> ring)
  have cx := hcut _ (.head _)
  have cz := hcut _ (.tail _ (.head _))
  simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at cx cz
  simp only [hk0, hk1, hk2, hk3, hk4] at cx cz
  have hx := Complex.slitPlane_ne_zero cx
  have hz := Complex.slitPlane_ne_zero cz
  have sX := SlopeAt.of_deriv (f := fun v : ℂ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v : ℂ => k1 + k2 * v + k3 * v ^ 2 + k4 * v ^ 3) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hz
  have sU := (sX.mul sZ).congr (g := fun v => (Interp.complex.withExt E).ext.fn "Px" [v]) (.of_forall hU)
  have dX : ∀ s, (PowerExt.complexWith E).powDefined t s := fun s => .inl cx
  have dZ : ∀ s, (PowerExt.complexWith E).powDefined (k1 + k2 * t + k3 * t ^ 2 + k4 * t ^ 3) s := fun s => .inl cz
  have H2 := (L.pow_exponent_split he H1).1
  have hC0 := L.deriv_ratio_mul sX sU sZ (dX q) H2 (dZ q) (by ring)
  have nX := L.alg.ne_zero _ _ (dX q)
  have nZ := L.alg.ne_zero _ _ (dZ q)
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact dZ _
  · repeat' apply And.intro
    all_goals first | trivial | exact hk | exact H2 | exact dX _ | exact dZ _ | exact mul_ne_zero nX nZ
  · linear_combination ((Interp.complex.withExt E).ext.fn "u" [t]) * L.power_from_factors he (hU t) H1 (dX p) (dZ p)

end OSR.Rubi.S1_3_2
