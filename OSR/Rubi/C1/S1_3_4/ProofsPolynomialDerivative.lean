module

public import OSR.FractionalPower.LiteralPowers
public import OSR.Rubi.C1.S1_3_4.Stated2
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.4: reductions with the derivative of a polynomial -/

namespace OSR.Rubi.S1_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hK : I.ext.Gives Heads.constant.sym Heads.constantMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction_given (by decide) fun env hc x hF => ?_
  simp only [rule18, CondF, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩, c1, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hk := (hK _ _).1 h3
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPoly.everywhere hq) x
  dsimp only [Heads.coefficient, Heads.exponent, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have p1 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1) (r := P.pow (I.ext.fn "Qn" [x]) p * I.ext.fn "Qn" [x]) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have p2 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1 + -1) (r := P.pow (I.ext.fn "Qn" [x]) p) 1 0 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_zero, mul_one])
  have Hn := L.pow.ne_zero _ _ H
  simp only [hN, hKN] at c2 c3
  have hc0 := (hasDerivAt_const x _).congr_of_eventuallyEq (.of_forall fun v => (hk v x).2)
  dsimp only at hc0
  have hA := ((((L.pow.deriv (I.ext.fn "Qn" [x]) (p + 1) p1.1).comp x hD2).const_mul KM).mul_const (N * (p + 1) * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at hc0 ⊢
  refine ⟨_, hA, hc0, ?_⟩
  have e : p + 1 - 1 = p := by ring
  simp only [hD1, e]
  simp only [p1, p2, hdp, hdq, hD2, Filter.eventually_true, hN, hKN, hM, hKM, hD1, c1, c2, c3, H, Hn, not_or, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, one_ne_zero, or_false, false_or, mul_eq_zero, exists_const]
  field_simp
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.constant, Heads.derivative],
    fun E hE => rule18_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule18.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule18.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule18.heads]) _ rfl)
      (hE Heads.constant (by simp [rule18.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule18.heads]) _ rfl)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.constant, Heads.derivative],
    fun E hE => rule18_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule18.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule18.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule18.heads]) _ rfl)
      (hE Heads.constant (by simp [rule18.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule18.heads]) _ rfl)⟩

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, CondF, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, c1, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPoly.everywhere hq) x
  dsimp only [Heads.coefficient, Heads.exponent, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have p1 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1) (r := P.pow (I.ext.fn "Qn" [x]) p * I.ext.fn "Qn" [x]) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have p2 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1 + -1) (r := P.pow (I.ext.fn "Qn" [x]) p) 1 0 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_zero, mul_one])
  have Hn := L.pow.ne_zero _ _ H
  simp only [hN, hKN] at c2 c3
  simp only [hN, hKN, hM, hKM, hD1]
  simp only [p1, p2, hdp, hdq, hD2, Filter.eventually_true, hN, hKN, hM, hKM, hD1, c1, c2, c3, H, Hn, not_or, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, one_ne_zero, or_false, false_or, mul_eq_zero, exists_const]
  field_simp
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.derivative],
    fun E hE => rule20_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule20.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule20.heads]) _ rfl)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.derivative],
    fun E hE => rule20_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule20.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule20.heads]) _ rfl)⟩

theorem rule21_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning) :
    AntiderivRecHoldsF I P "x" rule21.conditions (away rule21.body rule21.excluded) rule21.result rule21.integrals := by
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, away, zero_div, add_zero, List.cons_append, List.nil_append, CondF, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF_literal L.pow, literalPowers, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, definedSomewhereF_literal L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨⟨⟨_, eM⟩, ⟨_, eN⟩⟩, c1⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, _⟩, _⟩⟩ := hc
  obtain ⟨⟨-, -, H⟩, hx0⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPoly.everywhere hq) x
  dsimp only [Heads.coefficient, Heads.exponent, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have p1 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1) (r := P.pow (I.ext.fn "Qn" [x]) p * I.ext.fn "Qn" [x]) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have p2 := L.shift (v := I.ext.fn "Qn" [x]) (e := p + 1 + -1) (r := P.pow (I.ext.fn "Qn" [x]) p) 1 0 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_zero, mul_one])
  have Hn := L.pow.ne_zero _ _ H
  simp only [hN, hKN, hM] at c1 c3
  have c2 : True := trivial
  have q1 := L.int_pow (v := x) (e := (M : 𝕜) + -1 * N) (r := x ^ ((M : ℤ) - N)) ((M : ℤ) - N) hx0 (by push_cast; ring) rfl
  have q2 := L.int_pow (v := x) (e := (M : 𝕜) + -1 * N + 1) (r := x ^ ((M : ℤ) - N) * x) ((M : ℤ) - N + 1) hx0
    (by push_cast; ring) (zpow_add_one₀ hx0 _)
  have q3 := L.int_pow (v := x) (e := (M : 𝕜) + -1 * N + 1 + -1) (r := x ^ ((M : ℤ) - N)) ((M : ℤ) - N) hx0
    (by push_cast; ring) rfl
  simp only [hN, hKN, hM, hKM, hD1]
  simp only [p1, p2, q1, q2, q3, hx0, hdp, hdq, hD2, Filter.eventually_true, hN, hKN, hM, hKM, hD1, c1, c2, c3, H, Hn, not_or, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, one_ne_zero, or_false, false_or, mul_eq_zero, exists_const]
  field_simp
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.derivative],
    fun E hE => ⟨excludedIsolated_x _ _, rule21_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule21.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule21.heads]) _ rfl)⟩⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.derivative],
    fun E hE => ⟨excludedIsolated_x _ _, rule21_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule21.heads]) _ rfl)
      (hE Heads.derivative (by simp [rule21.heads]) _ rfl)⟩⟩

end OSR.Rubi.S1_3_4
