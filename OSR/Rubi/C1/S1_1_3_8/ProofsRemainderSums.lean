module

public import OSR.Rubi.C1.S1_1_3_8.Stated4
public import OSR.Toolkit.BoundedDegree
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.PolynomialSums
public import OSR.Toolkit.ReductionGivenDerivative
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.8: reductions with the coefficients of a remainder -/

namespace OSR.Rubi.S1_1_3_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning)
    (hK : I.ext.Gives Heads.constant.sym Heads.constantMeaning) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction_given (by decide) fun env hc x hF => ?_
  simp only [rule13, CondF, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨z, hz⟩, cn, ⟨s2, h2⟩, hdS, ⟨ckd, K, hk⟩, c1, c2, c3⟩ := hc
  have hz0 : 0 < z := LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, z = N := ⟨z.toNat, (Int.toNat_of_nonneg hz0.le).symm⟩
  have hN0 : N ≠ 0 := by omega
  have hN : env "n" = (N : 𝕜) := by rw [hz, Int.cast_natCast]
  have hf := (hP _ _).1 h2
  have hdf : ∀ v, I.ext.fnDefined "S" [v] := fun v => (hf.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (((hP _ _).1 h1).choose_spec v).1
  have hT := toPoly_eval hf
  have hdeg := natDegree_lt_of_constant LP hX hK (f := ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩) hN0 (by
    rw [hN] at hdS
    exact hdS.imp (fun h => h.2) fun h => h.2)
  have hcc := fun i : ℕ => coeff_eq hC hf i rfl
  dsimp only [Heads.coefficient] at hcc
  simp only [hdf] at hcc
  have hcd := fun i => (hcc i).1
  have hneg : ∀ i : ℕ, ((i : ℤ) < 0) = False := fun i => eq_false (not_lt.2 (Int.natCast_nonneg i))
  have k1 : ∀ i : ℕ, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i")))) i ∧ (fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i")))) i =
      ((N : 𝕜) * (env "p" + 1) + i + 1) * (Heads.toPoly (PFun.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)).coeff i * x ^ i := fun i => by
    simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, hN, toInt_natCast, hdf, hcd, zpow_natCast, Option.some.injEq, exists_eq_left', hneg, false_imp_iff, exists_const, and_self]
    simp only [(hcc i).2, true_and]
  have hS1 := sum_value hS (f := ⟨fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i"))),
      fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i")))⟩) (b := (N : 𝕜) + -1 * 1) N (by ring) _ fun i _ => k1 i
  have he1 : ∃ v, (fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i")))) v := ⟨((0 : ℕ) : 𝕜), (k1 0).1⟩
  rw [weighted_sum _ _ x hdeg, hT] at hS1
  have hder : HasDerivAt (fun v => I.ext.fn "S" [v]) ((Heads.toPoly (PFun.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)).derivative.eval x) x :=
    ((Heads.toPoly (PFun.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)).hasDerivAt x).congr_of_eventuallyEq (.of_forall fun v => (hT v).symm)
  generalize ((Heads.toPoly (PFun.val ⟨fun v => I.ext.fn "S" [v], fun v => I.ext.fnDefined "S" [v]⟩)).derivative).eval x = S' at *
  clear k1 hcc hcd
  dsimp only at hS1
  simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, Heads.finiteSum, hN, hdf, exists_const, true_and, and_true] at hS1 he1
  have hB : env "b" ^ (K + 1) ≠ 0 := zpow_ne_zero _ c2
  have hkb := L.int_pow (v := env "b") (e := I.ext.fn "k" [(N : 𝕜)] + 1) (r := env "b" ^ (K + 1)) (K + 1) c2
    (by rw [← hN, hk]; push_cast; ring) rfl
  have hNz : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN0
  rw [hN] at ckd
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hdf, hdq, hN, ckd, hkb, toInt_ofNat, toInt_neg_one, zpow_ofNat, zpow_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, Int.reduceNeg, Int.reduceNegSucc, false_imp_iff, forall_const, forall_true_left, exists_const, true_and, and_true] at hF ⊢
  simp only [hS1, he1, true_and, and_true]
  clear hS1 he1 hT hdeg hdS h1 h2 hf
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  obtain ⟨Hm, H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hWn := L.alg.ne_zero _ _ Hm
  have pm := L.shift (v := x) (e := -1 * m) (r := (P.pow x m)⁻¹) (-1) 0 Hm rfl (by push_cast; ring)
    (by rw [zpow_neg_one, zpow_zero, mul_one])
  have hy := ((L.pow.deriv x (N : 𝕜) H1).const_mul b).const_add a
  have p1 := L.shift (v := a + b * P.pow x N) (e := p + 1) (r := P.pow (a + b * P.pow x N) p * (a + b * P.pow x N)) 1 1 H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hz1 := (L.pow.deriv _ (p + 1) p1.1).comp x hy
  have p2 : P.pow (a + b * P.pow x N) (p + 1 - 1) = P.pow (a + b * P.pow x N) p := by rw [add_sub_cancel_right]
  have p3 := L.shift (v := x) (e := (N : 𝕜) - 1) (r := P.pow x N * x⁻¹) 1 (-1) H1
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have hA := ((((hasDerivAt_id' x).const_mul (-1)).mul hder).mul hz1).mul_const (a ^ 2 * N * (p + 1) * b ^ (K + 1))⁻¹
  simp only [Hm, H1, H2, H2n, p1.1, pm.1, hB, c1, c3, hNz, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply, p1.2, p2, p3.2, pm.2]
  generalize P.pow (a + b * P.pow x N) p = Z at *
  generalize P.pow x N = X at *
  generalize P.pow x m = W at *
  generalize b ^ (K + 1) = B at *
  field_simp
  ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.finiteSum, Heads.constant],
    fun E hE => rule13_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule13.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule13.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule13.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rule13.heads]) _ rfl)
      (hE Heads.constant (by simp [rule13.heads]) _ rfl)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.finiteSum, Heads.constant],
    fun E hE => rule13_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule13.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule13.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule13.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rule13.heads]) _ rfl)
      (hE Heads.constant (by simp [rule13.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_3_8
