module

public import OSR.Rubi.C1.S1_3_3.Stated4
public import OSR.Rubi.C1.S1_3_3.StatedPolynomialAbsoluteValues
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.3: polynomials whose factors have powers -/

namespace OSR.Rubi.S1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule20])
    (by simp [Supported, rule20.heads, Heads.polyQ, Heads.exponent]) fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  have hX := hE Heads.exponent (by simp [rule20.heads]) _ rfl
  have hP := hE Heads.polyQ (by simp [rule20.heads]) _ rfl
  simp only [rule20, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p, env "r" = r at *
  obtain ⟨⟨s1, h1⟩, r1, r2, ⟨hk, K, hK⟩, ⟨_, e0⟩, c1⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.complex.withExt E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  simp only [hdf, true_and, and_true] at hF ⊢
  obtain ⟨⟨H0, H1⟩, u0⟩ := hF.self_of_nhds
  have UN := L.pow.ne_zero _ _ H1
  have hz := right_ne_zero_of_mul UN
  have hx := L.pow.ne_zero _ _ H0
  generalize hq : p + -1 * (Interp.complex.withExt E).ext.fn "k" [p] = q at *
  have he : q = p + -1 * (K : ℂ) := by rw [← hq, hK]
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨.of_forall fun v => trivial, (Varies.var t).congr fun v => by simp only [val, Function.update_self]⟩
    · exact ⟨.of_forall fun v => ⟨⟨trivial, trivial⟩, by simpa only [evalArgs, eval, val, withHoles, evalArgsF, evalF, Function.update_self] using hdf v⟩,
        (IsPoly.varies hX hf c1 t).congr fun v => by simp only [val, withHoles, evalArgsF, evalF, Function.update_self]⟩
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
  have sX := SlopeAt.of_deriv (f := fun v : ℂ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v => (Interp.complex.withExt E).ext.fn "Px" [v]) (t := t) (IsPoly.differentiableAt hf t).hasDerivAt hz
  have sU := (sX.pow L H0).mul sZ
  have dX : ∀ s, (PowerExt.complexWith E).powDefined (t) s := fun s => .inl cx
  have dZ : ∀ s, (PowerExt.complexWith E).powDefined ((Interp.complex.withExt E).ext.fn "Px" [t]) s := fun s => .inl cz
  have H2 := (L.pow_exponent_split he H1).1
  have hC0 := L.deriv_ratio_mul (sX) sU (sZ) (dX (r * q)) H2 (dZ q) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (r * q))
  have nZ := L.alg.ne_zero _ _ (dZ q)

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact dZ _
  · repeat' apply And.intro
    all_goals first | trivial | exact hk | exact H0 | exact H2 | exact dX _ | exact dZ _ | exact mul_ne_zero nX nZ
  · linear_combination ((Interp.complex.withExt E).ext.fn "Fx" [t]) * L.power_from_power he rfl H1 H0 (dX _) (dZ p)

theorem rule20_corrected_v2fractional_real : CRule.HoldsFX rule20_corrected.heads rule20_corrected .real := by
  refine ⟨by simp [Supported, rule20_corrected.heads, Heads.polyQ], fun E hE => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_deriv (by decide) fun env hc t hF => ?_
  have hP := hE Heads.polyQ (by simp [rule20_corrected.heads]) _ rfl
  simp only [rule20_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p, env "r" = r at *
  obtain ⟨s1, h1⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.real.withExt E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  simp only [hdf, true_and, and_true] at hF ⊢
  obtain ⟨⟨H0, H1⟩, u0⟩ := hF.self_of_nhds
  have UN := L.pow.ne_zero _ _ H1
  have hz := right_ne_zero_of_mul UN
  have hx := L.pow.ne_zero _ _ H0
  have sX := SlopeAt.of_deriv (f := fun v : ℝ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v => (Interp.real.withExt E).ext.fn "Px" [v]) (t := t) (IsPoly.differentiableAt hf t).hasDerivAt hz
  have sU := (sX.pow L H0).mul sZ
  have dX : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (t)) s := fun s => powDefined_abs (E := E) hx s
  have dZ : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs ((Interp.real.withExt E).ext.fn "Px" [t])) s := fun s => powDefined_abs (E := E) hz s
  have H2 := H1
  have hC0 := L.deriv_ratio_mul (sX.abs E) sU (sZ.abs E) (dX (p * r)) H2 (dZ p) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (p * r))
  have nZ := L.alg.ne_zero _ _ (dZ p)
  have aX : ∀ u, (Interp.real.withExt E).fnDefined .abs u := absDefined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact u0 | exact dX _ | exact dZ _ | exact aX _
  · repeat' apply And.intro
    all_goals first | trivial | exact H0 | exact H2 | exact dX _ | exact dZ _ | exact aX _ | exact mul_ne_zero nX nZ
  · rw [mul_assoc, inv_mul_cancel_left₀ (mul_ne_zero nX nZ)]

end OSR.Rubi.S1_3_3
