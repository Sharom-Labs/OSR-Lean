module

public import OSR.FractionalPower.LiteralPowers
public import OSR.Rubi.C1.S1_3_4.Stated2
public import OSR.Rubi.C1.S1_3_4.StatedPolynomialAbsoluteValues
public import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.4: polynomials, with logarithms and inverse functions in the result -/

namespace OSR.Rubi.S1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rule17_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hK : I.ext.Gives Heads.constant.sym Heads.constantMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : LogOn I.ln S) (hS : ∀ u, S u → I.lnDefined u) (env : String → 𝕜)
    (hc : Conds I P env rule17.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule17.body)
    (hcut : S (val I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule17.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule17.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule17.result) ∧
      ∀ i ∈ rule17.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule17.body := by
  simp only [rule17, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPoly.everywhere hq) t
  dsimp only [Heads.coefficient, Heads.exponent, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hk := (hK _ _).1 h3
  have hc0 := (hasDerivAt_const t _).congr_of_eventuallyEq (.of_forall fun v => (hk v t).2)
  dsimp only at hc0
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at hc0 ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hc0, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

/-- Off the branch cut of the logarithm. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule17.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.constant, Heads.derivative])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      have L := Laws.complexWith E
      have hc := L.conds hcs
      have hP := hE Heads.polyQ (by simp [rule17.heads]) _ rfl
      have hX := hE Heads.exponent (by simp [rule17.heads]) _ rfl
      obtain rfl := List.mem_singleton.1 he
      simp only [rule17, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc
      have hq := (hP _ _).1 hc.2.1.2
      refine ⟨.of_forall fun v => (L.read _ _).2.2 ?_, ?_⟩
      · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        exact (hq.choose_spec v).1
      · refine Varies.congr ?_ fun v => (L.read _ _).1
        exact (IsPoly.varies hX hq hc.2.2.2.1.2 t).congr fun v => by simp only [rule17, val, withHoles, evalArgsF, evalF, Function.update_self]
    ) fun E hE env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule17_parts (Laws.offLog E) (hE Heads.polyQ (by simp [rule17.heads]) _ rfl) (hE Heads.coefficient (by simp [rule17.heads]) _ rfl) (hE Heads.exponent (by simp [rule17.heads]) _ rfl) (hE Heads.constant (by simp [rule17.heads]) _ rfl) (hE Heads.derivative (by simp [rule17.heads]) _ rfl) (LogOn.offLog E) (fun u hu => hu)
      env hc t hF.self_of_nhds.1 (hF.self_of_nhds.2 _ (.head _))
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rule17_corrected_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hK : I.ext.Gives Heads.constant.sym Heads.constantMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : LogOn (fun v => I.ln (I.fn .abs v)) S) (hS : ∀ u, S u → I.fnDefined .abs u ∧ I.lnDefined (I.fn .abs u)) (env : String → 𝕜)
    (hc : Conds I P env rule17_corrected.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule17_corrected.body)
    (hcut : S (val I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule17_corrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule17_corrected.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule17_corrected.result) ∧
      ∀ i ∈ rule17_corrected.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule17_corrected.body := by
  simp only [rule17_corrected, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPoly.everywhere hq) t
  dsimp only [Heads.coefficient, Heads.exponent, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hk := (hK _ _).1 h3
  have hc0 := (hasDerivAt_const t _).congr_of_eventuallyEq (.of_forall fun v => (hk v t).2)
  dsimp only at hc0
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at hc0 ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hc0, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

theorem rule17_corrected_v2fractional_real : CRule.HoldsFX rule17_corrected.heads rule17_corrected .real :=
  ⟨by simp [Supported, rule17_corrected.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.constant, Heads.derivative], fun E hE => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule17_corrected_parts (Laws.realWith E) (hE Heads.polyQ (by simp [rule17_corrected.heads]) _ rfl) (hE Heads.coefficient (by simp [rule17_corrected.heads]) _ rfl) (hE Heads.exponent (by simp [rule17_corrected.heads]) _ rfl) (hE Heads.constant (by simp [rule17_corrected.heads]) _ rfl) (hE Heads.derivative (by simp [rule17_corrected.heads]) _ rfl) (LogOn.abs E)
      (fun u hu => ⟨absDefined_real E u, (lnDefined_abs_real E u).2 hu⟩) env hc t hF.self_of_nhds (by
        have hF := hF.self_of_nhds
        simp only [rule17_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal (PowerCalc.realWith E), literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal (PowerCalc.realWith E), Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hF ⊢
        exact hF.2.2)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

theorem rule19_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : LogOn I.ln S) (hS : ∀ u, S u → I.lnDefined u) (env : String → 𝕜)
    (hc : Conds I P env rule19.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule19.body)
    (hcut : S (val I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule19.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule19.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule19.result) ∧
      ∀ i ∈ rule19.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule19.body := by
  simp only [rule19, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPoly.everywhere hq) t
  dsimp only [Heads.coefficient, Heads.exponent, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

/-- Off the branch cut of the logarithm. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule19.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.derivative])
    (fun E hE => cutThin_of_varies fun env hcs t hF e he => by
      have L := Laws.complexWith E
      have hc := L.conds hcs
      have hP := hE Heads.polyQ (by simp [rule19.heads]) _ rfl
      have hX := hE Heads.exponent (by simp [rule19.heads]) _ rfl
      obtain rfl := List.mem_singleton.1 he
      simp only [rule19, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc
      have hq := (hP _ _).1 hc.2.1.2
      refine ⟨.of_forall fun v => (L.read _ _).2.2 ?_, ?_⟩
      · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        exact (hq.choose_spec v).1
      · refine Varies.congr ?_ fun v => (L.read _ _).1
        exact (IsPoly.varies hX hq hc.2.2.1.2 t).congr fun v => by simp only [rule19, val, withHoles, evalArgsF, evalF, Function.update_self]
    ) fun E hE env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule19_parts (Laws.offLog E) (hE Heads.polyQ (by simp [rule19.heads]) _ rfl) (hE Heads.coefficient (by simp [rule19.heads]) _ rfl) (hE Heads.exponent (by simp [rule19.heads]) _ rfl) (hE Heads.derivative (by simp [rule19.heads]) _ rfl) (LogOn.offLog E) (fun u hu => hu)
      env hc t hF.self_of_nhds.1 (hF.self_of_nhds.2 _ (.head _))
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rule19_corrected_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : LogOn (fun v => I.ln (I.fn .abs v)) S) (hS : ∀ u, S u → I.fnDefined .abs u ∧ I.lnDefined (I.fn .abs u)) (env : String → 𝕜)
    (hc : Conds I P env rule19_corrected.conditions) (t : 𝕜) (hF : Dom I P (Function.update env "x" t) rule19_corrected.body)
    (hcut : S (val I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule19_corrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rule19_corrected.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule19_corrected.result) ∧
      ∀ i ∈ rule19_corrected.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule19_corrected.body := by
  simp only [rule19_corrected, List.mem_singleton, forall_eq, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPoly.everywhere hq) t
  dsimp only [Heads.coefficient, Heads.exponent, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

theorem rule19_corrected_v2fractional_real : CRule.HoldsFX rule19_corrected.heads rule19_corrected .real :=
  ⟨by simp [Supported, rule19_corrected.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.derivative], fun E hE => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule19_corrected_parts (Laws.realWith E) (hE Heads.polyQ (by simp [rule19_corrected.heads]) _ rfl) (hE Heads.coefficient (by simp [rule19_corrected.heads]) _ rfl) (hE Heads.exponent (by simp [rule19_corrected.heads]) _ rfl) (hE Heads.derivative (by simp [rule19_corrected.heads]) _ rfl) (LogOn.abs E)
      (fun u hu => ⟨absDefined_real E u, (lnDefined_abs_real E u).2 hu⟩) env hc t hF.self_of_nhds (by
        have hF := hF.self_of_nhds
        simp only [rule19_corrected, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal (PowerCalc.realWith E), literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal (PowerCalc.realWith E), Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hF ⊢
        exact hF.2.2)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

end OSR.Rubi.S1_3_4
