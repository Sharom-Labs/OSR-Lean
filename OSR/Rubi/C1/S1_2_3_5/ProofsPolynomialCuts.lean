module

public import OSR.Rubi.C1.S1_2_3_5.Stated2
public import OSR.Rubi.C1.S1_2_3_5.StatedPolynomialAbsoluteValues
public import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LogAbs
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.QuadraticRootQuotient
import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.5: polynomials, with logarithms and inverse functions in the result -/

namespace OSR.Rubi.S1_2_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rule12_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    {S : 𝕜 → Prop} (G : LogOn I.ln S) (hS : ∀ u, S u → I.lnDefined u) (env : String → 𝕜)
    (hc : Conds I P env rule12.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule12.body)
    (hcut : S (val I P (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule12.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule12.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule12.result) ∧
      ∀ i ∈ rule12.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule12.body := by
  simp only [rule12, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [Heads.coefficient, Heads.exponent] at hM hKM
  have Hn := G.ne _ hcut
  have hT : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have p1 := L.shift (v := a + b * t + c * t ^ 2) (e := p + 1) (r := P.pow (a + b * t + c * t ^ 2) p * (a + b * t + c * t ^ 2)) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hA := (((G.comp hT hcut).const_mul (P.pow c p * KM)).mul_const (2 : 𝕜)⁻¹)
  have H2 := L.alg.ne_zero _ _ H
  simp only [hM, hKM] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, H, p1, mul_ne_zero H2 Hn, not_false_eq_true, and_self, or_true]
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, Hn, hS _ hcut, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [p1]
    generalize a + b * t + c * t ^ 2 = T at *
    field_simp
    ring

/-- Off the branch cut of the logarithm. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule12.heads, Heads.polyQ, Heads.coefficient, Heads.exponent])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      have L := Laws.complexWith E
      have hc := L.conds hcs
      have hP := hE Heads.polyQ (by simp [rule12.heads]) _ rfl
      have hX := hE Heads.exponent (by simp [rule12.heads]) _ rfl
      obtain rfl := List.mem_singleton.1 he
      have hc0 : env "c" ≠ 0 := by
        simp only [rule12, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc
        exact L.pow.ne_zero _ _ hc.2.1
      refine ⟨.of_forall fun v => ?_, ?_⟩
      · simp only [DefinedF, true_and, and_true]
        exact .inl ⟨rfl, 2, by simp [evalF], fun h => by omega⟩
      · refine Varies.congr ?_ fun v => (L.read _ _).1
        exact (varies_polynomial (p := C (env "c") * X ^ 2 + C (env "b") * X + C (env "a")) (by rw [natDegree_quadratic hc0]; decide) t).congr fun v => by simp only [rule12, val, Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true, zpow_ofNat]; simp; ring
    ) fun E hE env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule12_parts (Laws.offLog E) (hE Heads.polyQ (by simp [rule12.heads]) _ rfl) (hE Heads.coefficient (by simp [rule12.heads]) _ rfl) (hE Heads.exponent (by simp [rule12.heads]) _ rfl) (LogOn.offLog E) (fun u hu => hu)
      env hc t hF.self_of_nhds.1 (hF.self_of_nhds.2 _ (.head _))
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rule12_corrected_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    {S : 𝕜 → Prop} (G : LogOn (fun v => I.ln (I.fn .abs v)) S) (hS : ∀ u, S u → I.fnDefined .abs u ∧ I.lnDefined (I.fn .abs u)) (env : String → 𝕜)
    (hc : Conds I P env rule12_corrected.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule12_corrected.body)
    (hcut : S (val I P (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule12_corrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule12_corrected.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule12_corrected.result) ∧
      ∀ i ∈ rule12_corrected.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule12_corrected.body := by
  simp only [rule12_corrected, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [Heads.coefficient, Heads.exponent] at hM hKM
  have Hn := G.ne _ hcut
  have hT : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have p1 := L.shift (v := a + b * t + c * t ^ 2) (e := p + 1) (r := P.pow (a + b * t + c * t ^ 2) p * (a + b * t + c * t ^ 2)) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hA := (((G.comp hT hcut).const_mul (P.pow c p * KM)).mul_const (2 : 𝕜)⁻¹)
  have H2 := L.alg.ne_zero _ _ H
  simp only [hM, hKM] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, H, p1, mul_ne_zero H2 Hn, not_false_eq_true, and_self, or_true]
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, Hn, hS _ hcut, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [p1]
    generalize a + b * t + c * t ^ 2 = T at *
    field_simp
    ring

theorem rule12_corrected_v2fractional_real : CRule.HoldsFX rule12_corrected.heads rule12_corrected .real :=
  ⟨by simp [Supported, rule12_corrected.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule12_corrected_parts (Laws.realWith E) (hE Heads.polyQ (by simp [rule12_corrected.heads]) _ rfl) (hE Heads.coefficient (by simp [rule12_corrected.heads]) _ rfl) (hE Heads.exponent (by simp [rule12_corrected.heads]) _ rfl) (LogOn.abs E)
      (fun u hu => ⟨absDefined_real E u, (lnDefined_abs_real E u).2 hu⟩) env hc t hF.self_of_nhds (by
        have hF := hF.self_of_nhds
        simp only [rule12_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hF ⊢
        exact (Laws.realWith E).pow.ne_zero _ _ hF.2)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

theorem one_sub_ne {𝕜 : Type} [Field 𝕜] {w : 𝕜} (h : 1 - w ^ 2 ≠ 0) : 1 + -1 * w ≠ 0 := fun e =>
  h (by linear_combination (1 + w) * e)

theorem ratio_ne {𝕜 : Type} [Field 𝕜] {w : 𝕜} (h : 1 - w ^ 2 ≠ 0) : (1 + w) * (1 + -1 * w)⁻¹ ≠ 0 :=
  mul_ne_zero (fun e => h (by linear_combination (1 - w) * e)) (inv_ne_zero (one_sub_ne h))

theorem rule13_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) (ic : InvCalc I)
    (hr : ∀ u p : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → I.rootDefined u 2) (env : String → 𝕜)
    (hc : Conds I P env rule13.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule13.body)
    (hg : ∀ w : 𝕜, w = (env "b" + 2 * env "c" * t) * (2 * I.root (env "c") 2 * I.root (env "a" + env "b" * t + env "c" * t ^ 2) 2)⁻¹ →
      1 - w ^ 2 ≠ 0 → (I.fnDefined .arctanh w) ∧ HasDerivAt (I.fn .arctanh) (1 - w ^ 2)⁻¹ w) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule13.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule13.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule13.result) ∧
      ∀ i ∈ rule13.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule13.body := by
  simp only [rule13, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, np, hbc, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [Heads.coefficient, Heads.exponent] at hM hKM
  have r1 := hr _ _ np hcp
  have r2 := hr _ _ np H
  obtain ⟨c1, c2, c3⟩ := L.pow_add_half hcp r1
  obtain ⟨t1, t2, t3⟩ := L.pow_add_half H r2
  have hT := L.pow.ne_zero _ _ H
  have hc0 : c ≠ 0 := L.pow.ne_zero _ _ hcp
  have H2 := L.alg.ne_zero _ _ H
  have H3 := L.alg.ne_zero _ _ t1
  obtain ⟨q1, q2⟩ := InvCalc.quadratic_root_quotient ic (a := a) (b := b) (c := c) (s := 1) (t := t) (by norm_num) hc0 (by rwa [one_mul]) r2 hT
  simp only [one_mul] at q1 q2
  have q3 : 1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 := by
    rw [q1]
    exact mul_ne_zero (fun h => hbc (by linear_combination -h)) (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc0) hT))
  obtain ⟨g1, g2⟩ := hg _ rfl q3
  have hA := (HasDerivAt.comp t g2 q2).const_mul (P.pow c p * KM)
  simp only [hM, hKM] at ⊢
  refine ⟨_, fun _ => 1, _, fun v z => (by rw [one_mul]; rfl), hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, H, c1, t1, H3, not_false_eq_true, and_self, or_true]
  · have h2 : 2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c3) t3
    simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, r1, r2, h2, g1, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [c2, t2]
    generalize (1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2) = Q at *
    generalize I.root (c) 2 = S at *
    generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
    generalize P.pow (a + b * t + c * t ^ 2) p = Y at *
    field_simp
    ring

/-- Off the branch cut of the inverse hyperbolic tangent. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule13.heads, Heads.polyQ, Heads.coefficient, Heads.exponent])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have L := Laws.complexWith E
      have hc := L.conds hcs
      have hF' := hF.mono fun v hv => (L.read _ _).2.1 hv
      clear hF
      simp only [rule13, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF'
      obtain ⟨-, np, hbc, hcp, -⟩ := hc
      have r1 := complex_rootDefined_of_power np hcp
      have c3 := (L.pow_add_half hcp r1).2.2
      have hc0 : env "c" ≠ 0 := L.pow.ne_zero _ _ hcp
      have h2 := hF'.mono fun v hv => And.intro (complex_rootDefined_of_power np hv.2) (L.pow.ne_zero _ _ hv.2)
      refine ⟨h2.mono fun v hv => (L.read _ _).2.2 ?_, ?_⟩
      · have h3 := mul_ne_zero (mul_ne_zero two_ne_zero c3) (L.root_ne hv.1 hv.2)
        simp only [rule13, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, r1, hv.1, h3, not_false_eq_true, and_self, or_true]
      · refine Varies.congr (varies_quadratic_root_quotient (E := E) (a := env "a") (b := env "b") (c := env "c") (s := 1)
          (by norm_num) hc0 (fun h => hbc (by linear_combination -h)) (by rwa [one_mul]) h2) fun v => ?_
        rw [(L.read _ _).1]
        simp only [rule13, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        rw [one_mul (env "c")]; ring) fun E hE env hc t hF => by
    have hcut := hF.self_of_nhds.2 _ (.head _)
    simp only [rule13, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hcut
    rw [show ∀ z : ℂ, 1 + -1 * z ^ 2 = 1 - z ^ 2 from fun z => by ring] at hcut
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule13_parts (Laws.offLog E) (hE Heads.polyQ (by simp [rule13.heads]) _ rfl) (hE Heads.coefficient (by simp [rule13.heads]) _ rfl) (hE Heads.exponent (by simp [rule13.heads]) _ rfl) (invCalc_offLog E)
      (fun u p h1 h2 => complex_rootDefined_of_power (E := E) h1 h2) env hc t hF.self_of_nhds.1 (fun w e _ => have h := arctanhDefined_of_one_sub_sq (E := E) (z := w) (by rw [e]; exact hcut); ⟨h, (invCalc_offLog E).arctanh w h⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rule13_corrected_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) (ic : InvCalc I)
    (hr : ∀ u p : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → I.rootDefined u 2) (env : String → 𝕜)
    (hc : Conds I P env rule13_corrected.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule13_corrected.body)
    (hg : ∀ w : 𝕜, w = (env "b" + 2 * env "c" * t) * (2 * I.root (env "c") 2 * I.root (env "a" + env "b" * t + env "c" * t ^ 2) 2)⁻¹ →
      1 - w ^ 2 ≠ 0 → (I.fnDefined .abs ((1 + w) * (1 + -1 * w)⁻¹) ∧ I.lnDefined (I.fn .abs ((1 + w) * (1 + -1 * w)⁻¹))) ∧ HasDerivAt (fun w => 2⁻¹ * I.ln (I.fn .abs ((1 + w) * (1 + -1 * w)⁻¹))) (1 - w ^ 2)⁻¹ w) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule13_corrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule13_corrected.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule13_corrected.result) ∧
      ∀ i ∈ rule13_corrected.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule13_corrected.body := by
  simp only [rule13_corrected, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, np, hbc, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [Heads.coefficient, Heads.exponent] at hM hKM
  have r1 := hr _ _ np hcp
  have r2 := hr _ _ np H
  obtain ⟨c1, c2, c3⟩ := L.pow_add_half hcp r1
  obtain ⟨t1, t2, t3⟩ := L.pow_add_half H r2
  have hT := L.pow.ne_zero _ _ H
  have hc0 : c ≠ 0 := L.pow.ne_zero _ _ hcp
  have H2 := L.alg.ne_zero _ _ H
  have H3 := L.alg.ne_zero _ _ t1
  obtain ⟨q1, q2⟩ := InvCalc.quadratic_root_quotient ic (a := a) (b := b) (c := c) (s := 1) (t := t) (by norm_num) hc0 (by rwa [one_mul]) r2 hT
  simp only [one_mul] at q1 q2
  have q3 : 1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 := by
    rw [q1]
    exact mul_ne_zero (fun h => hbc (by linear_combination -h)) (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc0) hT))
  obtain ⟨g1, g2⟩ := hg _ rfl q3
  have hA := (HasDerivAt.comp t g2 q2).const_mul (P.pow c p * KM)
  simp only [hM, hKM] at ⊢
  refine ⟨_, fun _ => 1, _, fun v z => (by rw [one_mul]; rfl), hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, H, c1, t1, H3, not_false_eq_true, and_self, or_true]
  · have h2 : 2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c3) t3
    simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, r1, r2, h2, g1, one_sub_ne q3, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [c2, t2]
    generalize (1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2) = Q at *
    generalize I.root (c) 2 = S at *
    generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
    generalize P.pow (a + b * t + c * t ^ 2) p = Y at *
    field_simp
    ring

theorem rule13_corrected_v2fractional_real : CRule.HoldsFX rule13_corrected.heads rule13_corrected .real :=
  ⟨by simp [Supported, rule13_corrected.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule13_corrected_parts (Laws.realWith E) (hE Heads.polyQ (by simp [rule13_corrected.heads]) _ rfl) (hE Heads.coefficient (by simp [rule13_corrected.heads]) _ rfl) (hE Heads.exponent (by simp [rule13_corrected.heads]) _ rfl) (InvCalc.realWith E)
      (fun u p h1 h2 => real_rootDefined_of_power h1 h2) env hc t hF.self_of_nhds (fun w _ hw => ⟨⟨absDefined_real E _, (lnDefined_abs_real E _).2 (ratio_ne hw)⟩, hasDerivAt_log_ratio hw⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

theorem rule14_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) (ic : InvCalc I)
    (hr : ∀ u p : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → I.rootDefined u 2) (env : String → 𝕜)
    (hc : Conds I P env rule14.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule14.body)
    (hg : ∀ w : 𝕜, w = (env "b" + 2 * env "c" * t) * (2 * I.root (-1 * env "c") 2 * I.root (env "a" + env "b" * t + env "c" * t ^ 2) 2)⁻¹ →
      1 + w ^ 2 ≠ 0 → (I.arctanDefined w) ∧ HasDerivAt I.arctan (1 + w ^ 2)⁻¹ w) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule14.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule14.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule14.result) ∧
      ∀ i ∈ rule14.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule14.body := by
  simp only [rule14, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, np, hbc, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [Heads.coefficient, Heads.exponent] at hM hKM
  have r1 := hr _ _ np hcp
  have r2 := hr _ _ np H
  obtain ⟨c1, c2, c3⟩ := L.pow_add_half hcp r1
  obtain ⟨t1, t2, t3⟩ := L.pow_add_half H r2
  have hT := L.pow.ne_zero _ _ H
  have hc0 : c ≠ 0 := fun h => L.pow.ne_zero _ _ hcp (by rw [h, mul_zero])
  have H2 := L.alg.ne_zero _ _ H
  have H3 := L.alg.ne_zero _ _ t1
  obtain ⟨q1, q2⟩ := InvCalc.quadratic_root_quotient ic (a := a) (b := b) (c := c) (s := -1) (t := t) (by norm_num) hc0 r1 r2 hT
  have q3 : 1 - -1 * ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 := by
    rw [q1]
    exact mul_ne_zero (fun h => hbc (by linear_combination -h)) (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc0) hT))
  rw [show 1 - -1 * ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 = 1 + ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 by ring] at q2 q3
  obtain ⟨g1, g2⟩ := hg _ rfl q3
  have hA := (HasDerivAt.comp t g2 q2).const_mul (-1 * P.pow (-1 * c) p * KM)
  simp only [hM, hKM] at ⊢
  refine ⟨_, fun _ => 1, _, fun v z => (by rw [one_mul]; rfl), hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, H, c1, t1, H3, not_false_eq_true, and_self, or_true]
  · have h2 : 2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c3) t3
    simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, r1, r2, h2, g1, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [c2, t2]
    generalize (1 + ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2) = Q at *
    generalize I.root (-1 * c) 2 = S at *
    generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
    generalize P.pow (a + b * t + c * t ^ 2) p = Y at *
    field_simp
    ring

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.polyQ, Heads.coefficient, Heads.exponent], fun E hE => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule14_parts (Laws.realWith E) (hE Heads.polyQ (by simp [rule14.heads]) _ rfl) (hE Heads.coefficient (by simp [rule14.heads]) _ rfl) (hE Heads.exponent (by simp [rule14.heads]) _ rfl) (InvCalc.realWith E)
      (fun u p h1 h2 => real_rootDefined_of_power h1 h2) env hc t hF.self_of_nhds (fun w _ hw => ⟨trivial, (ArctanCalc.realWith E).arctan w trivial⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule14.heads, Heads.polyQ, Heads.coefficient, Heads.exponent])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have L := Laws.complexWith E
      have hc := L.conds hcs
      have hF' := hF.mono fun v hv => (L.read _ _).2.1 hv
      clear hF
      simp only [rule14, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF'
      obtain ⟨-, np, hbc, hcp, -⟩ := hc
      have r1 := complex_rootDefined_of_power np hcp
      have c3 := (L.pow_add_half hcp r1).2.2
      have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hcp (by rw [h, mul_zero])
      have h2 := hF'.mono fun v hv => And.intro (complex_rootDefined_of_power np hv.2) (L.pow.ne_zero _ _ hv.2)
      refine ⟨h2.mono fun v hv => (L.read _ _).2.2 ?_, ?_⟩
      · have h3 := mul_ne_zero (mul_ne_zero two_ne_zero c3) (L.root_ne hv.1 hv.2)
        simp only [rule14, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, r1, hv.1, h3, not_false_eq_true, and_self, or_true]
      · refine Varies.congr (varies_quadratic_root_quotient (E := E) (a := env "a") (b := env "b") (c := env "c") (s := (-1))
          (by norm_num) hc0 (fun h => hbc (by linear_combination -h)) r1 h2) fun v => ?_
        rw [(L.read _ _).1]
        simp only [rule14, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        ring) fun E hE env hc t hF => by
    have hcut := hF.self_of_nhds.2 _ (.head _)
    simp only [rule14, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hcut
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule14_parts (Laws.offLog E) (hE Heads.polyQ (by simp [rule14.heads]) _ rfl) (hE Heads.coefficient (by simp [rule14.heads]) _ rfl) (hE Heads.exponent (by simp [rule14.heads]) _ rfl) (invCalc_offLog E)
      (fun u p h1 h2 => complex_rootDefined_of_power (E := E) h1 h2) env hc t hF.self_of_nhds.1 (fun w e _ => ⟨by rw [e]; exact hcut, (ArctanCalc.offLog E).arctan w (by rw [e]; exact hcut)⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

end OSR.Rubi.S1_2_3_5
