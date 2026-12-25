module

public import OSR.Rubi.C1.S1_3_1.Stated2
public import OSR.Rubi.C1.S1_3_1.StatedPolynomialAbsoluteValues
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.1: polynomials whose factors have powers -/

namespace OSR.Rubi.S1_3_1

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
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three (PolyLaws.complexWith E) hC hX hf (.inr c1.symm)
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3, true_and, and_true, and_self] at c2 c4 hF ⊢
  simp only [hdf, exists_const, true_and, and_true, and_self] at c2 c4 hF ⊢
  have hU : ∀ v, (Interp.complex.withExt E).ext.fn "Px" [v] = v * (k1 + k2 * v + k3 * v ^ 2) := fun v => by
    rw [hv v, c4]; ring
  obtain ⟨u0, H1⟩ := hF.self_of_nhds
  generalize hq : p + -1 * (Interp.complex.withExt E).ext.fn "k" [p] = q at *
  have he : q = p + -1 * (K : ℂ) := by rw [← hq, hK]
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨.of_forall fun v => trivial, (Varies.var t).congr fun v => by simp only [val, Function.update_self]⟩
    · refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C k3 * X ^ 2 + C k2 * X + C k1) (by rw [natDegree_quadratic c2]; decide) t).congr fun v => ?_⟩
      all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
      all_goals simp only [hk0, hk1, hk2, hk3, and_true, true_and]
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
  simp only [hk0, hk1, hk2, hk3] at cx cz
  have hx := Complex.slitPlane_ne_zero cx
  have hz := Complex.slitPlane_ne_zero cz
  have sX := SlopeAt.of_deriv (f := fun v : ℂ => v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v : ℂ => k1 + k2 * v + k3 * v ^ 2) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hz
  have sU := (sX.mul sZ).congr (g := fun v => (Interp.complex.withExt E).ext.fn "Px" [v]) (.of_forall hU)
  have dX : ∀ s, (PowerExt.complexWith E).powDefined t s := fun s => .inl cx
  have dZ : ∀ s, (PowerExt.complexWith E).powDefined (k1 + k2 * t + k3 * t ^ 2) s := fun s => .inl cz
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

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule7])
    (by simp [Supported, rule7.heads, Heads.polyQ, Heads.coefficient, Heads.exponent]) fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  have hP := hE Heads.polyQ (by simp [rule7.heads]) _ rfl
  have hC := hE Heads.coefficient (by simp [rule7.heads]) _ rfl
  have hX := hE Heads.exponent (by simp [rule7.heads]) _ rfl
  simp only [rule7, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c4⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.complex.withExt E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three (PolyLaws.complexWith E) hC hX hf (.inr c1.symm)
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3, true_and, and_true, and_self] at c2 c4  hF ⊢
  simp only [hdf, exists_const, true_and, and_true, and_self] at c2 c4  hF ⊢
  have k00 := inv_ne_zero c2
  have hU : ∀ v, (Interp.complex.withExt E).ext.fn "Px" [v] = k3⁻¹ * ((k2 + k3 * v) * (k1 + k3 * v ^ 2)) := fun v => by
    rw [hv v, eq_inv_mul_iff_mul_eq₀ c2]; linear_combination -c4
  have H1 := hF.self_of_nhds
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C (k3) * X + C (k2)) (by rw [natDegree_linear c2]; decide) t).congr fun v => ?_⟩
      all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
      all_goals simp only [hk0, hk1, hk2, hk3, and_true, true_and]
      all_goals try simp only [hdf, exists_const, and_self]
      try (simp <;> ring)
    · refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C k3 * X ^ 2 + C 0 * X + C k1) (by rw [natDegree_quadratic c2]; decide) t).congr fun v => ?_⟩
      all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
      all_goals simp only [hk0, hk1, hk2, hk3, and_true, true_and]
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
  simp only [hk0, hk1, hk2, hk3] at cx cz
  have hx := Complex.slitPlane_ne_zero cx
  have hz := Complex.slitPlane_ne_zero cz
  have sX := SlopeAt.of_deriv (f := fun v : ℂ => k2 + k3 * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v : ℂ => k1 + k3 * v ^ 2) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hz
  have sU := (SlopeAt.const k00 t |>.mul (sX.mul sZ)).congr (g := fun v => (Interp.complex.withExt E).ext.fn "Px" [v]) (.of_forall hU)
  have dX : ∀ s, (PowerExt.complexWith E).powDefined _ s := fun s => .inl cx
  have dZ : ∀ s, (PowerExt.complexWith E).powDefined _ s := fun s => .inl cz
  have hC0 := L.deriv_ratio_mul sX sU sZ (dX (p)) H1 (dZ (p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (p))
  have nZ := L.alg.ne_zero _ _ (dZ (p))

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact dX _ | exact dZ _ | exact hdf _
  · repeat' apply And.intro
    all_goals first | trivial | exact H1 | exact dX _ | exact dZ _ | exact mul_ne_zero nX nZ | exact .inr (mul_ne_zero nX nZ) | exact fun _ => mul_ne_zero nX nZ
  · rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero nX nZ), mul_one]

theorem rule7_corrected_v2fractional_real : CRule.HoldsFX rule7_corrected.heads rule7_corrected .real := by
  refine ⟨by simp [Supported, rule7_corrected.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_deriv (by decide) fun env hc t hF => ?_
  have hP := hE Heads.polyQ (by simp [rule7_corrected.heads]) _ rfl
  have hC := hE Heads.coefficient (by simp [rule7_corrected.heads]) _ rfl
  have hX := hE Heads.exponent (by simp [rule7_corrected.heads]) _ rfl
  simp only [rule7_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c4⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.real.withExt E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three (PolyLaws.realWith E) hC hX hf (.inr c1.symm)
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3, true_and, and_true, and_self] at c2 c4  hF ⊢
  simp only [hdf, exists_const, true_and, and_true, and_self] at c2 c4  hF ⊢
  have k00 := inv_ne_zero c2
  have hU : ∀ v, (Interp.real.withExt E).ext.fn "Px" [v] = k3⁻¹ * ((k2 + k3 * v) * (k1 + k3 * v ^ 2)) := fun v => by
    rw [hv v, eq_inv_mul_iff_mul_eq₀ c2]; linear_combination -c4
  have H1 := hF.self_of_nhds
  have UN := L.pow.ne_zero _ _ H1
  rw [hU t] at UN
  have XZ := right_ne_zero_of_mul UN
  have hx := left_ne_zero_of_mul XZ
  have hz := right_ne_zero_of_mul XZ
  have sX := SlopeAt.of_deriv (f := fun v : ℝ => k2 + k3 * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v : ℝ => k1 + k3 * v ^ 2) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hz
  have sU := (SlopeAt.const k00 t |>.mul (sX.mul sZ)).congr (g := fun v => (Interp.real.withExt E).ext.fn "Px" [v]) (.of_forall hU)
  have dX : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (k2 + k3 * t)) s := fun s => powDefined_abs (E := E) hx s
  have dZ : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (k1 + k3 * t ^ 2)) s := fun s => powDefined_abs (E := E) hz s
  have hC0 := L.deriv_ratio_mul (sX.abs E) sU (sZ.abs E) (dX (p)) H1 (dZ (p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (p))
  have nZ := L.alg.ne_zero _ _ (dZ (p))
  have aX : ∀ u, (Interp.real.withExt E).fnDefined .abs u := absDefined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact dX _ | exact dZ _ | exact aX _ | exact hdf _
  · repeat' apply And.intro
    all_goals first | trivial | exact H1 | exact dX _ | exact dZ _ | exact aX _ | exact mul_ne_zero nX nZ | exact .inr (mul_ne_zero nX nZ) | exact fun _ => mul_ne_zero nX nZ
  · rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero nX nZ), mul_one]

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex := by
  refine holdsFX_offCut_factor ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rule10])
    (by simp [Supported, rule10.heads, Heads.polyQ, Heads.coefficient, Heads.exponent]) fun E hE env hc t hF => ?_
  have L := Laws.complexWith E
  have hP := hE Heads.polyQ (by simp [rule10.heads]) _ rfl
  have hC := hE Heads.coefficient (by simp [rule10.heads]) _ rfl
  have hX := hE Heads.exponent (by simp [rule10.heads]) _ rfl
  simp only [rule10, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c4, c5⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.complex.withExt E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three (PolyLaws.complexWith E) hC hX hf (.inr c1.symm)
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3, true_and, and_true, and_self] at c2 c4 c5 hF ⊢
  simp only [hdf, exists_const, true_and, and_true, and_self] at c2 c4 c5 hF ⊢
  have h4 : 4 * (k2 ^ 2 + -1 * 3 * k1 * k3) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 c5)
  have k00 := inv_ne_zero h4
  have hU : ∀ v, (Interp.complex.withExt E).ext.fn "Px" [v] = (4 * (k2 ^ 2 + -1 * 3 * k1 * k3) ^ 3)⁻¹ * ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) * (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v))) := fun v => by
    rw [hv v, eq_inv_mul_iff_mul_eq₀ h4]; linear_combination (27 * k0 * k3 ^ 2 + 27 * k1 * k3 ^ 2 * v - k2 ^ 3 - 9 * k2 ^ 2 * k3 * v) * c4
  have H1 := hF.self_of_nhds
  refine ⟨fun e he => ?_, fun hcut => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C (k3 * (k2 ^ 2 + -1 * 3 * k1 * k3)) * X + C (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2)) (by rw [natDegree_linear (mul_ne_zero c2 c5)]; decide) t).congr fun v => ?_⟩
      all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
      all_goals simp only [hk0, hk1, hk2, hk3, and_true, true_and]
      all_goals try simp only [hdf, exists_const, and_self]
      try (simp <;> ring)
    · refine ⟨.of_forall fun v => ?_, (varies_polynomial (p := C (2 * (k2 ^ 2 + -1 * 3 * k1 * k3)) * X + C (k1 * k2 + -1 * 9 * k0 * k3)) (by rw [natDegree_linear (mul_ne_zero two_ne_zero c5)]; decide) t).congr fun v => ?_⟩
      all_goals simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
      all_goals simp only [hk0, hk1, hk2, hk3, and_true, true_and]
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
  simp only [hk0, hk1, hk2, hk3] at cx cz
  have hx := Complex.slitPlane_ne_zero cx
  have hz := Complex.slitPlane_ne_zero cz
  have sX := SlopeAt.of_deriv (f := fun v : ℂ => k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v : ℂ => k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hz
  have sU := (SlopeAt.const k00 t |>.mul (sX.mul (sZ.mul sZ))).congr (g := fun v => (Interp.complex.withExt E).ext.fn "Px" [v]) (.of_forall hU)
  have dX : ∀ s, (PowerExt.complexWith E).powDefined _ s := fun s => .inl cx
  have dZ : ∀ s, (PowerExt.complexWith E).powDefined _ s := fun s => .inl cz
  have hC0 := L.deriv_ratio_mul sX sU sZ (dX (p)) H1 (dZ (2 * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (p))
  have nZ := L.alg.ne_zero _ _ (dZ (2 * p))

  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact dX _ | exact dZ _ | exact hdf _
  · repeat' apply And.intro
    all_goals first | trivial | exact H1 | exact dX _ | exact dZ _ | exact mul_ne_zero nX nZ | exact .inr (mul_ne_zero nX nZ) | exact fun _ => mul_ne_zero nX nZ
  · rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero nX nZ), mul_one]

theorem rule10_corrected_v2fractional_real : CRule.HoldsFX rule10_corrected.heads rule10_corrected .real := by
  refine ⟨by simp [Supported, rule10_corrected.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_deriv (by decide) fun env hc t hF => ?_
  have hP := hE Heads.polyQ (by simp [rule10_corrected.heads]) _ rfl
  have hC := hE Heads.coefficient (by simp [rule10_corrected.heads]) _ rfl
  have hX := hE Heads.exponent (by simp [rule10_corrected.heads]) _ rfl
  simp only [rule10_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c4, c5⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.real.withExt E).ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three (PolyLaws.realWith E) hC hX hf (.inr c1.symm)
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3, true_and, and_true, and_self] at c2 c4 c5 hF ⊢
  simp only [hdf, exists_const, true_and, and_true, and_self] at c2 c4 c5 hF ⊢
  have h4 : 4 * (k2 ^ 2 + -1 * 3 * k1 * k3) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 c5)
  have k00 := inv_ne_zero h4
  have hU : ∀ v, (Interp.real.withExt E).ext.fn "Px" [v] = (4 * (k2 ^ 2 + -1 * 3 * k1 * k3) ^ 3)⁻¹ * ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) * (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v))) := fun v => by
    rw [hv v, eq_inv_mul_iff_mul_eq₀ h4]; linear_combination (27 * k0 * k3 ^ 2 + 27 * k1 * k3 ^ 2 * v - k2 ^ 3 - 9 * k2 ^ 2 * k3 * v) * c4
  have H1 := hF.self_of_nhds
  have UN := L.pow.ne_zero _ _ H1
  rw [hU t] at UN
  have XZ := right_ne_zero_of_mul UN
  have hx := left_ne_zero_of_mul XZ
  have hz := left_ne_zero_of_mul (right_ne_zero_of_mul XZ)
  have sX := SlopeAt.of_deriv (f := fun v : ℝ => k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hx
  have sZ := SlopeAt.of_deriv (f := fun v : ℝ => k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * v) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop)) hz
  have sU := (SlopeAt.const k00 t |>.mul (sX.mul (sZ.mul sZ))).congr (g := fun v => (Interp.real.withExt E).ext.fn "Px" [v]) (.of_forall hU)
  have dX : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * t)) s := fun s => powDefined_abs (E := E) hx s
  have dZ : ∀ s, (PowerExt.realWith E).powDefined ((Interp.real.withExt E).fn .abs (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * t)) s := fun s => powDefined_abs (E := E) hz s
  have hC0 := L.deriv_ratio_mul (sX.abs E) sU (sZ.abs E) (dX (p)) H1 (dZ (2 * p)) (by ring)
  have nX := L.alg.ne_zero _ _ (dX (p))
  have nZ := L.alg.ne_zero _ _ (dZ (2 * p))
  have aX : ∀ u, (Interp.real.withExt E).fnDefined .abs u := absDefined_real E
  refine ⟨?_, ?_, hC0, ?_⟩
  · repeat' apply And.intro
    all_goals first | trivial | exact dX _ | exact dZ _ | exact aX _ | exact hdf _
  · repeat' apply And.intro
    all_goals first | trivial | exact H1 | exact dX _ | exact dZ _ | exact aX _ | exact mul_ne_zero nX nZ | exact .inr (mul_ne_zero nX nZ) | exact fun _ => mul_ne_zero nX nZ
  · rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero nX nZ), mul_one]

end OSR.Rubi.S1_3_1
