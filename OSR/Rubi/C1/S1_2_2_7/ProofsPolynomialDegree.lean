module

public import OSR.Rubi.C1.S1_2_2_7.Stated2
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.7: reductions that lower the degree of a polynomial -/

namespace OSR.Rubi.S1_2_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule29.conditions (away rule29.body rule29.excluded) rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, away, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + b * x ^ 2 + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (b*x^2 + c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule29_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule29.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule29.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule29.heads]) _ rfl)⟩⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule29_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule29.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule29.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule29.heads]) _ rfl)⟩⟩

theorem rule30_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule30.conditions (away rule30.body rule30.excluded) rule30.result rule30.integrals := by
  refine L.reduction (derivative% rule30) rfl (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, away, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule30_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule30.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule30.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule30.heads]) _ rfl)⟩⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, rule30_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule30.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule30.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule30.heads]) _ rfl)⟩⟩

theorem listRule41_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" listRule41.conditions (away listRule41.body listRule41.excluded) listRule41.result listRule41.integrals := by
  refine L.reduction (derivative% listRule41) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, away, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + b * x ^ 2 + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (b*x^2 + c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem listRule41_v2fractional_real : CRule.HoldsFX listRule41.heads listRule41 .real :=
  ⟨by simp [Supported, listRule41.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, listRule41_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [listRule41.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule41.heads]) _ rfl)
      (hE Heads.exponent (by simp [listRule41.heads]) _ rfl)⟩⟩

theorem listRule41_v2fractional_complex : CRule.HoldsFX listRule41.heads listRule41 .complex :=
  ⟨by simp [Supported, listRule41.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, listRule41_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [listRule41.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule41.heads]) _ rfl)
      (hE Heads.exponent (by simp [listRule41.heads]) _ rfl)⟩⟩

theorem listRule42_reduction [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" listRule42.conditions (away listRule42.body listRule42.excluded) listRule42.result listRule42.integrals := by
  refine L.reduction (derivative% listRule42) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, away, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, ⟨R1, V1⟩⟩, hx0⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.coefficient, Heads.exponent] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 5)⁻¹)) ((N : ℤ) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 5 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 6)⁻¹)) ((N : ℤ) + (-6)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := x) (e := (N : 𝕜) + -1 * 6 + -1) (r := ((x) ^ ((N : ℤ)) * (((x)) ^ 7)⁻¹)) ((N : ℤ) + (-7)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, z0, V1a, V1b, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + -1 * 3 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem listRule42_v2fractional_real : CRule.HoldsFX listRule42.heads listRule42 .real :=
  ⟨by simp [Supported, listRule42.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, listRule42_reduction (Laws.realWith E)
      (hE Heads.polyQ (by simp [listRule42.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule42.heads]) _ rfl)
      (hE Heads.exponent (by simp [listRule42.heads]) _ rfl)⟩⟩

theorem listRule42_v2fractional_complex : CRule.HoldsFX listRule42.heads listRule42 .complex :=
  ⟨by simp [Supported, listRule42.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => ⟨excludedIsolated_x _ _, listRule42_reduction (Laws.complexWith E)
      (hE Heads.polyQ (by simp [listRule42.heads]) _ rfl)
      (hE Heads.coefficient (by simp [listRule42.heads]) _ rfl)
      (hE Heads.exponent (by simp [listRule42.heads]) _ rfl)⟩⟩

end OSR.Rubi.S1_2_2_7
