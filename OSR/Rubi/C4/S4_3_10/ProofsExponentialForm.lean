module

public import OSR.Rubi.C4.S4_3_10.Stated2
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.ExponentialForm

@[expose] public section

/-! # Rubi section 4.3.10: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi.S4_3_10

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule1.imaginaryVar "ι").conditions
      (rule1.imaginaryVar "ι").body (rule1.imaginaryVar "ι").result
      (rule1.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule1.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, -, -, hm, d0, -, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + k * I.pi + f * (0 + fz * ι) * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp_mul L (-2) (-(2 * ι * k * I.pi)) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  have D2 : 1 + (X0 ^ 2)⁻¹ ≠ 0 := by
    have : 1 + (X0 ^ 2)⁻¹ = (X0 ^ 2 + 1) * (X0 ^ 2)⁻¹ := by field_simp
    rw [this]; exact mul_ne_zero D0 (inv_ne_zero (pow_ne_zero 2 X00))
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule1.heads]) rule1 (by decide)
      (by decide) (rule1_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

theorem rule2_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule2.imaginaryVar "ι").conditions
      (rule2.imaginaryVar "ι").body (rule2.imaginaryVar "ι").result
      (rule2.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule2.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -, -, hm, d0, -, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + k * I.pi + f * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (2) (2 * ι * k * I.pi) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D1⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule2.heads]) rule2 (by decide)
      (by decide) (rule2_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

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
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, -, hm, d0, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + f * (0 + fz * ι) * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp (-2) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  have D2 : 1 + (X0 ^ 2)⁻¹ ≠ 0 := by
    have : 1 + (X0 ^ 2)⁻¹ = (X0 ^ 2 + 1) * (X0 ^ 2)⁻¹ := by field_simp
    rw [this]; exact mul_ne_zero D0 (inv_ne_zero (pow_ne_zero 2 X00))
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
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
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -, hm, d0, f0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + f * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D1⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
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

theorem rule17_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule17.imaginaryVar "ι").conditions
      (rule17.imaginaryVar "ι").body (rule17.imaginaryVar "ι").result
      (rule17.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule17.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -, hab, -, hm, d0, a0, b0, -, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + k * I.pi + f * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (2) (2 * ι * k * I.pi) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have F1 : (a + ι * b) * (a - ι * b) = a ^ 2 + b ^ 2 := by linear_combination (-b ^ 2) * hι
  have A1 : a + ι * b ≠ 0 := fun h => hab (by rw [← F1, h, zero_mul])
  have A2 : a - ι * b ≠ 0 := fun h => hab (by rw [← F1, h, mul_zero])
  rw [L.fn.tan_eq, s0, c0] at hW
  have D1 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 = (a + ι * b) * (X0 ^ 2 + 1) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹)) := by
    field_simp
    linear_combination (b ^ 2 * X0 ^ 2) * hι
  have D2 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 ≠ 0 := D1 ▸ mul_ne_zero (mul_ne_zero A1 D0) hW
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), mul_assoc (a ^ 2 + b ^ 2), x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨d0, m0⟩, A1⟩, ?_⟩
  rw [D1]
  generalize hw : a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹) = W at *
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule17.heads]) rule17 (by decide)
      (by decide) (rule17_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

theorem rule18_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I)
    (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" (rule18.imaginaryVar "ι").conditions
      (rule18.imaginaryVar "ι").body (rule18.imaginaryVar "ι").result
      (rule18.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule18.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, hab, -, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + f * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => O.combination 0 m 0 m 1 0 1 (by decide) hm hm (by push_cast; linear_combination h)
  have hp := L.pow.defined_of_eq 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have F1 : (a + ι * b) * (a - ι * b) = a ^ 2 + b ^ 2 := by linear_combination (-b ^ 2) * hι
  have A1 : a + ι * b ≠ 0 := fun h => hab (by rw [← F1, h, zero_mul])
  have A2 : a - ι * b ≠ 0 := fun h => hab (by rw [← F1, h, mul_zero])
  rw [L.fn.tan_eq, s0, c0] at hW
  have D1 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 = (a + ι * b) * (X0 ^ 2 + 1) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹)) := by
    field_simp
    linear_combination (b ^ 2 * X0 ^ 2) * hι
  have D2 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 ≠ 0 := D1 ▸ mul_ne_zero (mul_ne_zero A1 D0) hW
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨d0, m0⟩, A1⟩, ?_⟩
  rw [D1]
  generalize hw : a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹) = W at *
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | ring1
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule18.heads]) rule18 (by decide)
      (by decide) (rule18_exponential (Laws.complexWith E) (EulerLaws.complexWith E) (OrderLaws.complexWith E))⟩

theorem rule20_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule20.imaginaryVar "ι").conditions
      (rule20.imaginaryVar "ι").body (rule20.imaginaryVar "ι").result
      (rule20.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule20.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  obtain ⟨hι, hab, ⟨k, rfl⟩, -, -, -, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + f * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  have hW0 := L.pow.ne_zero _ _ hW
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have F1 : (a + ι * b) * (a - ι * b) = a ^ 2 + b ^ 2 := by linear_combination (-b ^ 2) * hι
  have A2 : a - ι * b ≠ 0 := fun h => hab (by rw [← F1, h, mul_zero])
  have eT : (a + b * I.tan (e + f * x)) * (X0 ^ 2 + 1) = a + ι * b + (a - ι * b) * X0 ^ 2 := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  rw [x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have eD : a ^ 2 + b ^ 2 + (a - ι * b) ^ 2 * X0 ^ 2 = (a - ι * b) * ((a + b * I.tan (e + f * x)) * (X0 ^ 2 + 1)) := by
    rw [eT]
    linear_combination (b ^ 2) * hι
  have D1 := mul_ne_zero A2 (mul_ne_zero hW0 D0)
  have eB : (a - ι * b)⁻¹ - 2 * ι * b * (a ^ 2 + b ^ 2 + (a - ι * b) ^ 2 * X0 ^ 2)⁻¹ = (a + b * I.tan (e + f * x))⁻¹ := by
    rw [eD]
    field_simp
    linear_combination eT
  rw [eB]
  have hn := L.pow.int_defined (a + b * I.tan (e + f * x))⁻¹ (-k) (inv_ne_zero hW0)
  push_cast at hn
  refine ⟨⟨hP, ⟨A2, eD ▸ D1⟩, hn⟩, ?_⟩
  rw [show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule20.heads]) rule20 (by decide)
      (by decide) (rule20_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end OSR.Rubi.S4_3_10
