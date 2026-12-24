module

public import OSR.Rubi.C4.S4_7_9.Proofs4
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.9: rewrites of the integrand as a sum or a product, over ℝ and ℂ -/

namespace OSR.Rubi.S4_7_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule98_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u) :
    AntiderivRecHoldsF I P "x" rule98.conditions rule98.body rule98.result rule98.integrals := by
  refine L.reduction (derivative% rule98) rfl (by decide) fun env hc x hF => ?_
  simp only [rule98, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨hA, hB⟩ := hF
  have hA0 := L.fn.tan_ne _ hA
  have hB0 := L.fn.tan_ne _ hB
  have hd : d ≠ 0 := by
    rintro rfl
    exact h2 (by rw [show b = 0 from pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1)]; ring)
  refine ⟨⟨L.fn.sec_of _ hA0, L.fn.sec_of _ hB0⟩, ⟨hd, hd, hd⟩, ?_⟩
  have q := L.fn.sq (a + b * x)
  rw [L.fn.tan_eq, L.fn.tan_eq, L.fn.sec_eq, L.fn.sec_eq]
  rcases mul_eq_zero.1 (show (b - d) * (b + d) = 0 by linear_combination h1) with h | h
  · obtain rfl : b = d := by linear_combination h
    have e1 := L.fn.cos_add (a + b * x) (c - a)
    have e2 := L.fn.sin_add (a + b * x) (c - a)
    rw [show a + b * x + (c - a) = c + b * x by ring] at e1 e2
    rw [show (b * c + -1 * a * b) * b⁻¹ = c - a by field_simp; ring]
    generalize I.sin (a + b * x) = S at *
    generalize I.cos (a + b * x) = C at *
    generalize I.sin (c + b * x) = S' at *
    generalize I.cos (c + b * x) = C' at *
    generalize I.cos (c - a) = X at *
    generalize I.sin (c - a) = Y at *
    have e3 : C * C' + S * S' = X := by rw [e1, e2]; linear_combination X * q
    field_simp
    linear_combination -e3
  · obtain rfl : b = -d := by linear_combination h
    have e1 := L.fn.cos_add (a + -d * x) (c + d * x)
    rw [show a + -d * x + (c + d * x) = a + c by ring] at e1
    rw [show (-d * c + -1 * a * d) * d⁻¹ = -(a + c) by field_simp; ring, hneg, e1]
    generalize I.sin (a + -d * x) = S at *
    generalize I.cos (a + -d * x) = C at *
    generalize I.sin (c + d * x) = S' at *
    generalize I.cos (c + d * x) = C' at *
    field_simp
    ring

theorem rule98_fractional_real : rule98.HoldsF .real := rule98_linear Laws.real Real.cos_neg

theorem rule98_fractional_complex : rule98.HoldsF .complex := rule98_linear Laws.complex Complex.cos_neg

end OSR.Rubi.S4_7_9

namespace OSR.Rubi.S4_7_9
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule99_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u) :
    AntiderivRecHoldsF I P "x" rule99.conditions rule99.body rule99.result rule99.integrals := by
  refine L.reduction (derivative% rule99) rfl (by decide) fun env hc x hF => ?_
  simp only [rule99, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨hA, hB⟩ := hF
  have hA0 := L.fn.cot_ne _ hA
  have hB0 := L.fn.cot_ne _ hB
  have hd : d ≠ 0 := by
    rintro rfl
    exact h2 (by rw [show b = 0 from pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1)]; ring)
  refine ⟨⟨L.fn.csc_of _ hA0, L.fn.csc_of _ hB0⟩, ⟨hd, hd⟩, ?_⟩
  have q := L.fn.sq (a + b * x)
  rw [L.fn.cot_eq, L.fn.cot_eq, L.fn.csc_eq, L.fn.csc_eq]
  rcases mul_eq_zero.1 (show (b - d) * (b + d) = 0 by linear_combination h1) with h | h
  · obtain rfl : b = d := by linear_combination h
    have e1 := L.fn.cos_add (a + b * x) (c - a)
    have e2 := L.fn.sin_add (a + b * x) (c - a)
    rw [show a + b * x + (c - a) = c + b * x by ring] at e1 e2
    rw [show (b * c + -1 * a * b) * b⁻¹ = c - a by field_simp; ring]
    generalize I.sin (a + b * x) = S at *
    generalize I.cos (a + b * x) = C at *
    generalize I.sin (c + b * x) = S' at *
    generalize I.cos (c + b * x) = C' at *
    generalize I.cos (c - a) = X at *
    generalize I.sin (c - a) = Y at *
    have e3 : C * C' + S * S' = X := by rw [e1, e2]; linear_combination X * q
    field_simp
    linear_combination -e3
  · obtain rfl : b = -d := by linear_combination h
    have e1 := L.fn.cos_add (a + -d * x) (c + d * x)
    rw [show a + -d * x + (c + d * x) = a + c by ring] at e1
    rw [show (-d * c + -1 * a * d) * d⁻¹ = -(a + c) by field_simp; ring, hneg, e1]
    generalize I.sin (a + -d * x) = S at *
    generalize I.cos (a + -d * x) = C at *
    generalize I.sin (c + d * x) = S' at *
    generalize I.cos (c + d * x) = C' at *
    field_simp
    ring

theorem rule99_fractional_real : rule99.HoldsF .real := rule99_linear Laws.real Real.cos_neg

theorem rule99_fractional_complex : rule99.HoldsF .complex := rule99_linear Laws.complex Complex.cos_neg

end OSR.Rubi.S4_7_9

namespace OSR.Rubi.S4_7_9
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule92_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule92, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "v" = v at *
  obtain ⟨⟨j, hj⟩, h1⟩ := hc
  obtain ⟨⟨hA, hP⟩, hT, hQ⟩ := hF
  have hT0 := L.fn.tan_ne _ hT
  obtain rfl : m = ((2 * j + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  obtain rfl : n = ((-(2 * j + 1) : ℤ) : 𝕜) := by push_cast at h1 ⊢; linear_combination h1
  have hB := L.pow.ne_zero _ _ hQ
  have e : a * I.cos v + b * I.sin v = I.cos v * (a + b * I.tan v) := by rw [L.fn.tan_eq]; field_simp
  have q1 := L.int_pow (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) (mul_ne_zero hT0 hB) rfl rfl
  have q2 := L.int_pow (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) hB rfl rfl
  have q3 := L.int_pow (e := ((2 * j + 1 : ℤ) : 𝕜)) (2 * j + 1) (L.pow.ne_zero _ _ hP) rfl rfl
  rw [e]
  refine ⟨q1.1, ?_⟩
  rw [q1.2, q2.2, q3.2, L.fn.sec_eq, mul_zpow, inv_zpow, zpow_neg (I.cos v)]

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_linear Laws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_linear Laws.complex

end OSR.Rubi.S4_7_9

namespace OSR.Rubi.S4_7_9
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule93_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93.conditions rule93.body rule93.result rule93.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule93, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "v" = v at *
  obtain ⟨⟨j, hj⟩, h1⟩ := hc
  obtain ⟨⟨hA, hP⟩, hT, hQ⟩ := hF
  have hT0 := L.fn.cot_ne _ hT
  obtain rfl : m = ((2 * j + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  obtain rfl : n = ((-(2 * j + 1) : ℤ) : 𝕜) := by push_cast at h1 ⊢; linear_combination h1
  have hB := L.pow.ne_zero _ _ hQ
  have e : b * I.cos v + a * I.sin v = I.sin v * (a + b * I.fn .cot v) := by rw [L.fn.cot_eq]; field_simp; ring
  have q1 := L.int_pow (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) (mul_ne_zero hT0 hB) rfl rfl
  have q2 := L.int_pow (e := ((-(2 * j + 1) : ℤ) : 𝕜)) (-(2 * j + 1)) hB rfl rfl
  have q3 := L.int_pow (e := ((2 * j + 1 : ℤ) : 𝕜)) (2 * j + 1) (L.pow.ne_zero _ _ hP) rfl rfl
  rw [e]
  refine ⟨q1.1, ?_⟩
  rw [q1.2, q2.2, q3.2, L.fn.csc_eq, mul_zpow, inv_zpow, zpow_neg (I.sin v)]

theorem rule93_fractional_real : rule93.HoldsF .real := rule93_linear Laws.real

theorem rule93_fractional_complex : rule93.HoldsF .complex := rule93_linear Laws.complex

end OSR.Rubi.S4_7_9
