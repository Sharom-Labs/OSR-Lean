module

public import OSR.Rubi.C1.S1_2_3_6.Stated3
public import OSR.Rubi.C1.S1_2_3_6.StatedReciprocalFactor
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SquareRootRatio

@[expose] public section

set_option linter.unusedSimpArgs false

/-! # Rubi section 1.2.3.6: the substitution y = 1/x with a factor that is constant near each point -/

namespace OSR.Rubi.S1_2_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex := by
  refine holdsFX_subst_cut_heads ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule17.heads, Heads.polyQ, Heads.exponent]) (fun E => ?_) fun E hE => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  have hP := hE Heads.polyQ (by simp [rule17.heads]) _ rfl
  have hX := hE Heads.exponent (by simp [rule17.heads]) _ rfl
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule17, Conds, CondVal, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one, exists_const, List.mem_singleton] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "d" = d, env "c" = c, env "n2" = n2 at *
  obtain ⟨⟨s1, h1⟩, hn2, -, e0⟩ := hc
  subst hn2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.complex.withExt E).ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  replace e0 : (Interp.complex.withExt E).ext.bindDefined ⟨"rubi1", "Expon"⟩ [⟨fun v => (Interp.complex.withExt E).ext.fn "Pq" [v], fun v => (Interp.complex.withExt E).ext.fnDefined "Pq" [v]⟩] [] := by
    have e1 := e0.2
    simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one, exists_const, List.mem_singleton] at e1
    exact e1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (Interp.complex.withExt E).ext.bind ⟨"rubi1", "Expon"⟩ [fun v => (Interp.complex.withExt E).ext.fn "Pq" [v]] [] = (N : ℂ) := ⟨_, hX.1 _ _⟩
  simp only [hN, hdf, e0, one_mul, exists_const, true_and, and_true] at hF e0 ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := d) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨hv.1.1, (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have vi := inv_ne_zero v0
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  have hu := hv.1.1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := n) (q := -1 * n) hv.1.2.1.1 (by ring)
  obtain ⟨d2, f2⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := 2 * n) (q := -2 * n) hv.1.2.1.2 (by ring)
  have w5 := (Laws.complexWith E).int_pow (v := v⁻¹) (e := (N : ℂ)) (r := v⁻¹ ^ (N : ℤ)) N vi (by push_cast; ring) rfl
  have w6 := (Laws.complexWith E).int_pow (v := v⁻¹) (e := -1) (r := v) (-1) vi (by push_cast; ring) (by rw [zpow_neg_one, inv_inv])
  have w7 := zpow_ne_zero (N : ℤ) vi
  have w4 : (PowerExt.complexWith E).powDefined v⁻¹ (m + N + 2) ∧ (PowerExt.complexWith E).pow v⁻¹ (m + N + 2) = (PowerExt.complexWith E).pow v⁻¹ m * (v⁻¹ ^ (N : ℤ) * v⁻¹ ^ 2) :=
    (Laws.complexWith E).shift (u := v⁻¹) 1 (N + 2) w1 rfl (by push_cast; ring) (by rw [zpow_one, zpow_add₀ vi, zpow_ofNat])
  rw [w2]
  simp only [w4, w5, w6, f0, f2, inv_inv, hdf, e0]
  have hY := hv.1.2.2
  generalize (PowerExt.complexWith E).pow v⁻¹ m = Y at w3 ⊢
  generalize v⁻¹ ^ (N : ℤ) = Z at w7 ⊢
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hu, hY, d0, d2, v0, vi, w1, w3, w6, w7, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, or_self, and_self, or_true, true_or]
  · field_simp

theorem rule17_corrected_v2fractional_real : CRule.HoldsFX rule17_corrected.heads rule17_corrected .real := by
  refine ⟨by simp [Supported, rule17_corrected.heads, Heads.polyQ, Heads.exponent], fun E hE => ?_⟩
  have hP := hE Heads.polyQ (by simp [rule17_corrected.heads]) _ rfl
  have hX := hE Heads.exponent (by simp [rule17_corrected.heads]) _ rfl
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  simp only [rule17, rule17_corrected, Conds, CondVal, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one, exists_const, List.mem_singleton, withExt_abs, withExt_abs_defined] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "d" = d, env "c" = c, env "n2" = n2 at *
  obtain ⟨hn2, ⟨s1, h1⟩, -, e0⟩ := hc
  subst hn2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, (Interp.real.withExt E).ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  replace e0 : (Interp.real.withExt E).ext.bindDefined ⟨"rubi1", "Expon"⟩ [⟨fun v => (Interp.real.withExt E).ext.fn "Pq" [v], fun v => (Interp.real.withExt E).ext.fnDefined "Pq" [v]⟩] [] := by
    have e1 := e0.2
    simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, exists_eq_left', Option.some.injEq, toInt_neg_one, toInt_ofNat, toInt_one, exists_const, List.mem_singleton] at e1
    exact e1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (Interp.real.withExt E).ext.bind ⟨"rubi1", "Expon"⟩ [fun v => (Interp.real.withExt E).ext.fn "Pq" [v]] [] = (N : ℝ) := ⟨_, hX.1 _ _⟩
  simp only [hN, hdf, e0, one_mul, exists_const, true_and, and_true] at hF e0 ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := d) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => hv.1)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have vi := inv_ne_zero v0
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  have hu := hv.1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.realWith E) (x := v) (n := n) (q := -1 * n) hv.2.1.1 (by ring)
  obtain ⟨d2, f2⟩ := PowerIdentities.pow_recip_neg (.realWith E) (x := v) (n := 2 * n) (q := -2 * n) hv.2.1.2 (by ring)
  have w5 := (Laws.realWith E).int_pow (v := v⁻¹) (e := (N : ℝ)) (r := v⁻¹ ^ (N : ℤ)) N vi (by push_cast; ring) rfl
  have w6 := (Laws.realWith E).int_pow (v := v⁻¹) (e := -1) (r := v) (-1) vi (by push_cast; ring) (by rw [zpow_neg_one, inv_inv])
  have w7 := zpow_ne_zero (N : ℤ) vi
  have w4 : (PowerExt.realWith E).powDefined v⁻¹ (N + 2) ∧ (PowerExt.realWith E).pow v⁻¹ (N + 2) = v⁻¹ ^ (N : ℤ) * v⁻¹ ^ 2 :=
    (Laws.realWith E).int_pow (N + 2) vi (by push_cast; ring) (by rw [zpow_add₀ vi, zpow_ofNat])
  rw [w2]
  simp only [w4, w5, w6, f0, f2, inv_inv, hdf, e0]
  have hY := hv.2.2
  generalize (PowerExt.realWith E).pow |v⁻¹| m = Y at w3 ⊢
  generalize v⁻¹ ^ (N : ℤ) = Z at w7 ⊢
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hu, hY, d0, d2, v0, vi, w1, w3, w6, w7, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, or_self, and_self, or_true, true_or]
  · field_simp

end OSR.Rubi.S1_2_3_6
