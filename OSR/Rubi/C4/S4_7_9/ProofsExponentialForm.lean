module

public import OSR.Rubi.C4.S4_7_9.Stated2
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.Toolkit.ExponentialForm

@[expose] public section

/-! # Rubi section 4.7.9: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi.S4_7_9
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule43_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule43.imaginaryVar "ι").conditions
      (rule43.imaginaryVar "ι").body (rule43.imaginaryVar "ι").result
      (rule43.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule43.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule43, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hF
  rw [c1] at h0
  have D0 : 1 + X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (1) * h)
  have D1 : X1 ^ 2 + 1 ≠ 0 := fun h => D0 (by linear_combination h)
  simp only [L.fn.tan_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule43.heads]) rule43 (by decide)
      (by decide) (rule43_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

theorem rule44_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule44.imaginaryVar "ι").conditions
      (rule44.imaginaryVar "ι").body (rule44.imaginaryVar "ι").result
      (rule44.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule44.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule44, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.cot_ne _ hF
  rw [s1] at h0
  have D0 : 1 - X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (ι * 1) * h)
  have D1 : X1 ^ 2 - 1 ≠ 0 := fun h => D0 (by linear_combination -h)
  simp only [L.fn.cot_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule44.heads]) rule44 (by decide)
      (by decide) (rule44_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

theorem rule45_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule45.imaginaryVar "ι").conditions
      (rule45.imaginaryVar "ι").body (rule45.imaginaryVar "ι").result
      (rule45.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule45.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule45, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.cot_ne _ hF
  rw [s1] at h0
  have D0 : 1 - X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (ι * 1) * h)
  have D1 : X1 ^ 2 - 1 ≠ 0 := fun h => D0 (by linear_combination -h)
  simp only [L.fn.cot_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule45.heads]) rule45 (by decide)
      (by decide) (rule45_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

theorem rule46_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule46.imaginaryVar "ι").conditions
      (rule46.imaginaryVar "ι").body (rule46.imaginaryVar "ι").result
      (rule46.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule46.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule46, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "ι" = ι at *
  obtain ⟨hι, -, -, -⟩ := hc
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (2) (2 * ι * (c + d * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hF
  rw [c1] at h0
  have D0 : 1 + X1 ^ 2 ≠ 0 := fun h => h0 (by field_simp; linear_combination (1) * h)
  have D1 : X1 ^ 2 + 1 ≠ 0 := fun h => D0 (by linear_combination h)
  simp only [L.fn.tan_eq, s0, c0, s1, c1, x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨D0, ?_⟩
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule46.heads]) rule46 (by decide)
      (by decide) (rule46_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

theorem rule3_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule3.imaginaryVar "ι").conditions
      (rule3.imaginaryVar "ι").body (rule3.imaginaryVar "ι").result
      (rule3.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule3.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have D1 : (a - ι * b * X0) ^ 2 = (-2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; linear_combination hab + (b ^ 2) * hι
  have D2 : a - ι * b * X0 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW (by rw [← D1, h]; ring)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (-2 * ι * b * X0) * ((a - ι * b * X0) ^ 2)⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule3.heads]) rule3 (by decide)
      (by decide) (rule3_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

theorem rule4_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule4.imaginaryVar "ι").conditions
      (rule4.imaginaryVar "ι").body (rule4.imaginaryVar "ι").result
      (rule4.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule4.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have D1 : (a + b * X0) ^ 2 = (2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; linear_combination hab
  have D2 : a + b * X0 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW (by rw [← D1, h]; ring)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (2 * b * X0) * ((a + b * X0) ^ 2)⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule4.heads]) rule4 (by decide)
      (by decide) (rule4_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

theorem rule5_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule5.imaginaryVar "ι").conditions
      (rule5.imaginaryVar "ι").body (rule5.imaginaryVar "ι").result
      (rule5.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule5.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have hr := (L.root_of_pos _ hab).1
  have hR := L.root_sq _ hr
  generalize I.root (a ^ 2 - b ^ 2) 2 = R at *
  have D1 : (a - R - ι * b * X0) * (a + R - ι * b * X0) = (-2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (-2 * ι * b * X0) * ((a - R - ι * b * X0) * (a + R - ι * b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, a - R - ι * b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, a + R - ι * b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) - ι * u * v = -ι * b ^ 2 * (X0 ^ 2 + 1) := by rw [← hu, ← hv]; linear_combination (-X0 ^ 2 * b ^ 2 * ι + 2 * X0 * a * b) * hι + ι * hR
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule5.heads]) rule5 (by decide)
      (by decide) (rule5_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

theorem rule6_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule6.imaginaryVar "ι").conditions
      (rule6.imaginaryVar "ι").body (rule6.imaginaryVar "ι").result
      (rule6.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule6.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have hr := (L.root_of_pos _ hab).1
  have hR := L.root_sq _ hr
  generalize I.root (a ^ 2 - b ^ 2) 2 = R at *
  have D1 : (a - R + b * X0) * (a + R + b * X0) = (2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (2 * b * X0) * ((a - R + b * X0) * (a + R + b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule6.heads]) rule6 (by decide)
      (by decide) (rule6_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

theorem rule7_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) (S : ScaleLaws I P) (S2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" (rule7.imaginaryVar "ι").conditions
      (rule7.imaginaryVar "ι").body (rule7.imaginaryVar "ι").result
      (rule7.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule7.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have hr : I.rootDefined (-a ^ 2 + b ^ 2) 2 := by
    have := (L.root_of_pos _ (S.neg_mul_pos 2 _ S2 hab).1).1
    rwa [neg_sub, sub_eq_neg_add] at this
  have hR := L.root_sq _ hr
  generalize I.root (-a ^ 2 + b ^ 2) 2 = R at *
  have D1 : (ι * a - R + b * X0) * (ι * a + R + b * X0) = (2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00) hW)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (2 * ι * b * X0) * ((ι * a - R + b * X0) * (ι * a + R + b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, ι * a - R + b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, ι * a + R + b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) - u * v = b ^ 2 * (X0 ^ 2 + 1) := by rw [← hu, ← hv]; grind
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule7.heads]) rule7 (by decide)
      (by decide) (rule7_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E) (ScaleLaws.complexWith E) (by simp [Interp.complex, Interp.withExt]))⟩

theorem rule8_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) (S : ScaleLaws I P) (S2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" (rule8.imaginaryVar "ι").conditions
      (rule8.imaginaryVar "ι").body (rule8.imaginaryVar "ι").result
      (rule8.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule8.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, -, hm, hab, f0, d0, a0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have hr : I.rootDefined (-a ^ 2 + b ^ 2) 2 := by
    have := (L.root_of_pos _ (S.neg_mul_pos 2 _ S2 hab).1).1
    rwa [neg_sub, sub_eq_neg_add] at this
  have hR := L.root_sq _ hr
  generalize I.root (-a ^ 2 + b ^ 2) 2 = R at *
  have D1 : (ι * a - R + ι * b * X0) * (ι * a + R + ι * b * X0) = (-2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00) hW)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (-2 * b * X0) * ((ι * a - R + ι * b * X0) * (ι * a + R + ι * b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, ι * a - R + ι * b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, ι * a + R + ι * b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) + ι * u * v = ι * b ^ 2 * (X0 ^ 2 - 1) := by rw [← hu, ← hv]; linear_combination (X0 ^ 2 * b ^ 2 * ι + 2 * X0 * a * b * ι + a ^ 2 * ι) * hι - ι * hR
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule8.heads]) rule8 (by decide)
      (by decide) (rule8_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E) (ScaleLaws.complexWith E) (by simp [Interp.complex, Interp.withExt]))⟩

theorem rule39_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (S : ScaleLaws I P) (S2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" (rule39.imaginaryVar "ι").conditions
      (rule39.imaginaryVar "ι").body (rule39.imaginaryVar "ι").result
      (rule39.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule39.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x1 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (a + b * x) := by rw [s0]; ring
  have b1 : (ι * X1⁻¹ - ι * X1) = 2 * I.sin (c + d * x) := by rw [s1]; ring
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.combo L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨⟨X10, e2⟩, ⟨X00, n1⟩⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule39.heads]) rule39 (by decide)
      (by decide) (rule39_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (ScaleLaws.complexWith E) (by simp [Interp.complex, Interp.withExt]))⟩

theorem rule40_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (S : ScaleLaws I P) (S2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" (rule40.imaginaryVar "ι").conditions
      (rule40.imaginaryVar "ι").body (rule40.imaginaryVar "ι").result
      (rule40.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule40.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x1 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x2 := E1.exp (-1) (-(ι * (c + d * x))) (by push_cast; ring)
  have x3 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (X0⁻¹ + X0) = 2 * I.cos (a + b * x) := by rw [c0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (c + d * x) := by rw [c1]; ring
  rw [x0, x1, x2, x3]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.combo L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨e2, n1⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule40.heads]) rule40 (by decide)
      (by decide) (rule40_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (ScaleLaws.complexWith E) (by simp [Interp.complex, Interp.withExt]))⟩

theorem rule41_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (S : ScaleLaws I P) (S2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" (rule41.imaginaryVar "ι").conditions
      (rule41.imaginaryVar "ι").body (rule41.imaginaryVar "ι").result
      (rule41.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule41.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (a + b * x) rfl
  have c0 := E0.cos (a + b * x) rfl
  have x0 := E0.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (c + d * x) rfl
  have c1 := E1.cos (c + d * x) rfl
  have x1 := E1.exp (-1) (-(ι * (c + d * x))) (by push_cast; ring)
  have x2 := E1.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (a + b * x) := by rw [s0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (c + d * x) := by rw [c1]; ring
  rw [x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b0, b1]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.combo L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨e2, ⟨X00, n1⟩⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule41.heads]) rule41 (by decide)
      (by decide) (rule41_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (ScaleLaws.complexWith E) (by simp [Interp.complex, Interp.withExt]))⟩

theorem rule42_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (S : ScaleLaws I P) (S2 : I.lt 0 2) :
    AntiderivRecHoldsF I P "x" (rule42.imaginaryVar "ι").conditions
      (rule42.imaginaryVar "ι").body (rule42.imaginaryVar "ι").result
      (rule42.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule42.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "ι" = ι at *
  obtain ⟨hι, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨hp, hq⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (c + d * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  obtain ⟨X1, E1⟩ : ∃ X, ExpForm I ι (a + b * x) X := ⟨_, L.expForm H hι _⟩
  have X10 := E1.ne
  have s1 := E1.sin (a + b * x) rfl
  have c1 := E1.cos (a + b * x) rfl
  have x1 := E1.exp (-1) (-(ι * (a + b * x))) (by push_cast; ring)
  have x2 := E1.exp (1) (ι * (a + b * x)) (by push_cast; ring)
  have b0 : (ι * X0⁻¹ - ι * X0) = 2 * I.sin (c + d * x) := by rw [s0]; ring
  have b1 : (X1⁻¹ + X1) = 2 * I.cos (a + b * x) := by rw [c1]; ring
  rw [x0, x1, x2]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  rw [b1, b0]
  have e2 := S.scale 2 _ q (.inr S2) two_ne_zero hq
  have n0 := L.pow.ne_zero _ _ hp
  have n1 := L.pow.int_defined _ k (mul_ne_zero two_ne_zero n0)
  obtain ⟨t0, r2⟩ := L.alg.mul_base 2 _ q (.inr S2) e2 hq
  obtain ⟨t1, t2⟩ := L.alg.combo L.pow 1 0 k ((k : 𝕜) + q) t0 t0 (by push_cast; ring)
  refine ⟨⟨⟨X00, e2⟩, n1⟩, ⟨t1, L.alg.ne_zero _ _ t1⟩, ?_⟩
  rw [r2, t2]
  simp only [L.pow.pow_int, mul_zpow, zpow_one, zpow_zero, mul_one]
  have n2 := L.alg.ne_zero _ _ t0
  have n3 := zpow_ne_zero k (two_ne_zero (α := 𝕜))
  field_simp

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule42.heads]) rule42 (by decide)
      (by decide) (rule42_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (ScaleLaws.complexWith E) (by simp [Interp.complex, Interp.withExt]))⟩

end OSR.Rubi.S4_7_9
