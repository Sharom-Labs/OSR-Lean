module

public import OSR.Rubi.C1.S1_1_3_7.Stated3
public import OSR.Rubi.C1.S1_1_3_7.Stated5
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialDerivative
public import OSR.Toolkit.PolynomialDivisionValues
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.PolynomialSums
public import OSR.Toolkit.ReductionGivenDerivative
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.7: results with a sum over coefficients or a remainder -/

namespace OSR.Rubi.S1_1_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction_given (by decide) fun env hc x hF => ?_
  simp only [rule5, CondF, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨-, e0⟩, -, e1⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have h0 := fun hg => denominators_ne_zero hX hS (f := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)
    (u := env "n" * env "p") hg e1
  replace h0 := h0 fun i hi => by
    simpa only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, ne_eq] using hi
  have hcd := fun i : ℕ => (coeff_eq hC hf i rfl).1
  dsimp only [Heads.coefficient] at hcd
  simp only [hdf] at hcd
  have key := weighted_quotients hC hX hS hf _ h0 (F := fun w => ⟨fun i => eval I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")])) (.pow (.var "x") (.var "i"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.var "i")) (.int 1)) (.int (-1)))), fun i => Defined I (Function.update (Function.update env "x" w) "i" i)
      (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")])) (.pow (.var "x") (.var "i"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.var "i")) (.int 1)) (.int (-1))))⟩) (fun w i hi => by
    simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_natCast, toInt_neg_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Heads.coefficient, hdf, hcd i, hi, zpow_natCast, not_lt.2 (Int.natCast_nonneg i), exists_const, and_self])
  obtain ⟨S, hS1, hS2⟩ := key
  simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, Heads.finiteSum, Heads.coefficient, Heads.exponent] at hS1 hS2
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨-, H1, H2⟩ := hF
  have he : ∃ v : 𝕜, (I.ext.bindDefined ⟨"rubi1", "Coeff"⟩ [⟨fun v => I.ext.fn "Pq" [v], fun _ => True⟩] [v] ∧
      ∃ n, I.toInt? v = some n ∧ (n < 0 → ¬x = 0)) ∧ ¬n * p + v + 1 = 0 :=
    ⟨((0 : ℕ) : 𝕜), ⟨hcd 0, 0, toInt_natCast I 0, fun h => absurd h (lt_irrefl _)⟩, h0 0 (Nat.zero_le _)⟩
  simp only [hdf, exists_const, true_and, toInt_neg_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left] at e0 hS1 ⊢
  simp only [hS1, e0, he, true_and, and_true]
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hy := ((L.pow.deriv x n H1).const_mul b).const_add a
  have hz := (L.pow.deriv _ p H2).comp x hy
  have hs := (hasDerivAt_id' x).mul (S.hasDerivAt x)
  have p1 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have p2 := L.shift (v := a + b * P.pow x n) (e := p - 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have p3 := L.shift (v := x) (e := n - 1) (r := P.pow x n * x⁻¹) 1 (-1) H1
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  refine ⟨_, hz.mul hs, hasDerivAt_const _ _, ⟨⟨H1, H2⟩, H1, p1.1⟩, ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply, ← hS2 x, p1.2, p2.2, p3.2]
  field_simp
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.finiteSum],
    fun E hE => rule5_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule5.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule5.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rule5.heads]) _ rfl)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.finiteSum],
    fun E hE => rule5_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule5.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule5.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rule5.heads]) _ rfl)⟩

theorem rule10_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction_given (by decide) fun env hc x hF => ?_
  simp only [rule10, CondF, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, ⟨z, hz⟩, cn, ⟨ckd, K, hk⟩, c1, c2, c3⟩ := hc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, z = N := ⟨z.toNat, (Int.toNat_of_nonneg (LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)).le).symm⟩
  have hN0 : N ≠ 0 := by
    have := LP.lt_intCast 0 z (by simpa only [hz, Int.cast_zero] using cn)
    omega
  replace hN : env "n" = (N : 𝕜) := by rw [hz, hN, Int.cast_natCast]
  have hK : I.toInt? (I.ext.fn "k" [(N : 𝕜)] + 1) = some (K + 1) := by
    rw [← hN, hk]
    simpa using I.toInt?_cast (K + 1)
  rw [hN] at ckd
  have hB : env "b" ^ (K + 1) ≠ 0 := zpow_ne_zero _ c2
  have hzN : ((N : ℤ) < 0) = False := eq_false (not_lt.2 (Int.natCast_nonneg N))
  have hkb := L.int_pow (v := env "b") (e := I.ext.fn "k" [(N : 𝕜)] + 1) (r := env "b" ^ (K + 1)) (K + 1) c2
    (by rw [← hN, hk]; push_cast; ring) rfl
  have hNz : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, hq⟩ := hf
  have ev : ∀ v, I.ext.fn "Pq" [v] = q.eval v := fun v => (hq v).2
  have key := division_values hQ hR (f := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")])))⟩)
    (g := ⟨fun v => eval I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
      fun v => Defined I (Function.update (Function.update env "x" x) "x" v)
        (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))⟩)
    ⟨Polynomial.C (env "b" ^ (K + 1)) * q, fun v => by
      simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, hN, hK, ckd, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, hdf, ev, zpow_natCast,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, and_self]⟩
    ⟨Polynomial.C (env "a") + Polynomial.C (env "b") * Polynomial.X ^ N, fun v => by
      simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, hN, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, and_self]⟩
    ⟨0, by
      simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, hN, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true, zpow_natCast, zero_pow hN0, mul_zero, add_zero]
      exact c1⟩
  obtain ⟨Q, R, k1, k2, k3⟩ := key
  have hR1 := derivative_value hD (f := ⟨fun v => v * R.eval v, fun _ => True⟩) (fun _ => trivial)
    ((hasDerivAt_id' x).mul (R.hasDerivAt x))
  replace k3 := k3 x
  simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative, hN, hK, ckd, hdf, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at k1 k2 k3 hR1
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hN, hdf, hK, ckd, c2, hzN, false_imp_iff, implies_true, not_false_eq_true, exists_eq', toInt_natCast, toInt_neg_one, toInt_one, Option.some.injEq, exists_eq_left', zpow_neg_one, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, exists_const, true_and, and_true] at hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [k1, k2, hR1, true_and, and_true, exists_const]
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hy := ((L.pow.deriv x (N : 𝕜) H1).const_mul b).const_add a
  have p1 := L.shift (v := a + b * P.pow x N) (e := p + 1) (r := P.pow (a + b * P.pow x N) p * (a + b * P.pow x N)) 1 1 H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hz := (L.pow.deriv _ (p + 1) p1.1).comp x hy
  have p2 : P.pow (a + b * P.pow x N) (p + 1 - 1) = P.pow (a + b * P.pow x N) p := by rw [add_sub_cancel_right]
  have p3 := L.shift (v := x) (e := (N : 𝕜) - 1) (r := P.pow x N * x⁻¹) 1 (-1) H1
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])
  have p4 := L.int_pow (v := x) (e := (N : 𝕜)) (r := x ^ (N : ℤ)) N H1n (by push_cast; ring) rfl
  rw [← p4.2] at k3
  have hA := ((((hasDerivAt_id' x).const_mul (-1)).mul (R.hasDerivAt x)).mul hz).mul_const (a * N * (p + 1) * b ^ (K + 1))⁻¹
  simp only [hkb, p1.1, H1, H2, hB, c1, c2, c3, hNz, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply, p1.2, p2, p3.2]
  generalize P.pow x N = X at *
  generalize b ^ (K + 1) = B at *
  generalize I.ext.fn "Pq" [x] = Y at *
  obtain rfl : Y = (Polynomial.eval x Q * (a + b * X) + Polynomial.eval x R) * B⁻¹ := by
    rw [← k3]
    field_simp
  field_simp
  ring

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative],
    fun E hE => rule10_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule10.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule10.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule10.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule10.heads]) _ rfl)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.derivative],
    fun E hE => rule10_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule10.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rule10.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rule10.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule10.heads]) _ rfl)⟩

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction_given (by decide) fun env hc x hF => ?_
  simp only [rule6, CondF, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, ⟨-, e0⟩, c5⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have hcd := fun i : ℕ => (coeff_eq hC hf i rfl)
  have hcd1 := fun i : ℕ => (hcd i).1
  dsimp only [Heads.coefficient] at hcd1
  simp only [hdf] at hcd1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  have hT := toPoly_eval hf
  have hS1 := lower_terms hC hX hS (F := ⟨fun i => eval I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i"))), fun i => Defined I (Function.update (Function.update env "x" x) "i" i)
      (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i")))⟩) hf (env "n" * (env "p" + 1)) x
      (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) (by ring) (fun i => by
    simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_natCast, hdf, hcd1 i, zpow_natCast, Heads.coefficient, Option.some.injEq, exists_eq_left', not_lt.2 (Int.natCast_nonneg i), false_imp_iff, exists_const, and_self])
  generalize Heads.toPoly (PFun.val ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩) = T at *
  dsimp only [Heads.coefficient, Heads.exponent, Heads.finiteSum] at hcd hN hS1 hT
  have he : ∃ v : 𝕜, I.ext.bindDefined ⟨"rubi1", "Coeff"⟩ [⟨fun v => I.ext.fn "Pq" [v], fun _ => True⟩] [v] ∧
      ∃ n, I.toInt? v = some n ∧ (n < 0 → ¬x = 0) :=
    ⟨((0 : ℕ) : 𝕜), hcd1 0, 0, toInt_natCast I 0, fun h => absurd h (lt_irrefl _)⟩
  simp only [Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hS1
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hF ⊢
  simp only [hdf, exists_const, true_and, and_true] at e0 hcd hS1 hF ⊢
  obtain ⟨N, hNd⟩ : ∃ N, N = T.natDegree := ⟨_, rfl⟩
  rw [← hNd] at hN hS1
  simp only [hS1, e0, he, true_and, and_true]
  rw [hN] at c5
  simp only [hN, (hcd N).1, (hcd N).2, true_and, and_true]
  generalize T.coeff N = K at *
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain rfl : n = (N : 𝕜) + 1 := by linear_combination -c5
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have q0 := L.int_pow (v := x) (e := (N : 𝕜)) (r := x ^ (N : ℤ)) N H1n (by push_cast; ring) rfl
  have q1 := L.int_pow (v := x) (e := (N : 𝕜) - 1) (r := x ^ (N : ℤ) * x⁻¹) (N - 1) H1n (by push_cast; ring) (zpow_sub_one₀ H1n _)
  have q2 := L.int_pow (v := x) (e := (N : 𝕜) + 1) (r := x ^ (N : ℤ) * x) (N + 1) H1n (by push_cast; ring) (zpow_add_one₀ H1n _)
  have q3 : P.pow x ((N : 𝕜) + 1 - 1) = x ^ (N : ℤ) := by rw [add_sub_cancel_right, q0.2]
  have hy := ((L.pow.deriv x _ H1).const_mul b).const_add a
  have p1 := L.shift (v := a + b * P.pow x ((N : 𝕜) + 1)) (e := p + 1) (r := P.pow (a + b * P.pow x ((N : 𝕜) + 1)) p * (a + b * P.pow x ((N : 𝕜) + 1))) 1 1 H2
    (by ring) (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hz := (L.pow.deriv _ (p + 1) p1.1).comp x hy
  have p2 : P.pow (a + b * P.pow x ((N : 𝕜) + 1)) (p + 1 - 1) = P.pow (a + b * P.pow x ((N : 𝕜) + 1)) p := by rw [add_sub_cancel_right]
  have hA := ((((((hasDerivAt_id' x).const_mul (-1 * b)).mul ((T.hasDerivAt x).add ((L.pow.deriv x _ q0.1).const_mul (-1 * K)))).const_add
    (a * K)).mul hz).mul_const (a * b * ((N : 𝕜) + 1) * (p + 1))⁻¹)
  simp only [← hT, H1, H2, p1.1, q0.1, c1, c2, c3, c4, mul_eq_zero, or_self, not_false_eq_true, true_and, and_true]
  refine ⟨_, hA, hasDerivAt_const _ _, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, p1.2, p2, q3, q0.2, q1.2, zpow_natCast]
  rw [q2.2] at H2n ⊢
  simp only [zpow_natCast] at H2n ⊢
  field_simp
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.finiteSum],
    fun E hE => rule6_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule6.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule6.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule6.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rule6.heads]) _ rfl)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.finiteSum],
    fun E hE => rule6_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule6.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule6.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule6.heads]) _ rfl)
      (hE Heads.finiteSum (by simp [rule6.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_3_7
