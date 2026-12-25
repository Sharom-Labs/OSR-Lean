module

public import OSR.Rubi.C4.S4_1_10.Stated2
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.10: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi.S4_1_10

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule31_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule31.imaginaryVar "ι").conditions
      (rule31.imaginaryVar "ι").body (rule31.imaginaryVar "ι").result
      (rule31.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule31.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, hab, -, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + f * (0 + fz * ι) * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp (-1) (-(ι * e) + f * fz * x) (by push_cast; linear_combination (f*fz*x) * hι)
  have x1 := E0.exp (-2) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  rw [s0] at hW ⊢
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have D : -(ι * b) + 2 * a * X0⁻¹ + ι * b * (X0 ^ 2)⁻¹ = 2 * X0⁻¹ * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; ring
  rw [D]
  generalize a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹) = W at *
  refine ⟨⟨hP, mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero X00)) hW⟩, ?_⟩
  field_simp

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule31.heads]) rule31 (by decide)
      (by decide) (rule31_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

theorem rule32_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule32.imaginaryVar "ι").conditions
      (rule32.imaginaryVar "ι").body (rule32.imaginaryVar "ι").result
      (rule32.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule32.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, hab, -, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + f * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (1) (ι * (e + f * x)) (by push_cast; ring)
  have x1 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  rw [s0] at hW ⊢
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have D : ι * b + 2 * a * X0 - ι * b * X0 ^ 2 = 2 * X0 * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; ring
  rw [D]
  generalize a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹) = W at *
  refine ⟨⟨hP, mul_ne_zero (mul_ne_zero two_ne_zero X00) hW⟩, ?_⟩
  field_simp

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule32.heads]) rule32 (by decide)
      (by decide) (rule32_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

theorem rule12_exponential [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule12.imaginaryVar "ι").conditions
      (rule12.imaginaryVar "ι").body (rule12.imaginaryVar "ι").result
      (rule12.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule12.imaginaryVar "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, -⟩ := hc
  obtain ⟨X0, E0⟩ : ∃ X, ExpForm I ι (e + k * I.pi + f * x) X := ⟨_, L.expForm H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (-1) (-(ι * k * I.pi)) (-(ι * (e + f * x))) (by push_cast; ring)
  have x1 := E0.exp_mul L (1) (ι * k * I.pi) (ι * (e + f * x)) (by push_cast; ring)
  refine ⟨hF, ?_⟩
  rw [s0, mul_assoc (P.pow (c + d * x) m), mul_assoc (P.pow (c + d * x) m), x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  ring

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule12.heads]) rule12 (by decide)
      (by decide) (rule12_exponential (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end OSR.Rubi.S4_1_10
