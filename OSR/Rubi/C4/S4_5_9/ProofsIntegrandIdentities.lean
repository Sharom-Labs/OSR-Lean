module

public import OSR.Rubi.C4.S4_5_9.Proofs1
public import OSR.Rubi.C4.S4_5_9.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.5.9: integrands rewritten by an identity -/

namespace OSR.Rubi.S4_5_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule21_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hb, ⟨k, rfl⟩, -, -, -, -, -, c0, -⟩ := hc
  obtain ⟨H0, -, H1⟩ := hF
  have u0 := L.pow.ne_zero _ _ H1
  generalize I.fn .sec (d + e * x) = u at *
  have key : (b + 2 * c * u) ^ 2 = 4 * c * (a + b * u + c * u ^ 2) := by linear_combination hb
  have f0 : (4 : 𝕜) ≠ 0 := by norm_num
  have w0 : b + 2 * c * u ≠ 0 := fun h => mul_ne_zero (mul_ne_zero f0 c0) u0 (by rw [← key, h]; ring)
  rw [show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring]
  simp only [L.pow.pow_int]
  have h4 := zpow_ne_zero k f0
  have hk := zpow_ne_zero k c0
  refine ⟨⟨H0, H0, L.pow.int_defined _ _ w0⟩, ⟨⟨L.pow.int_defined _ _ f0, L.pow.int_defined _ _ c0⟩, mul_ne_zero h4 hk⟩, ?_⟩
  rw [zpow_mul, show (b + 2 * c * u) ^ (2 : ℤ) = (b + 2 * c * u) ^ 2 from zpow_ofNat _ 2, key, mul_zpow, mul_zpow]
  field_simp

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_linear Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_linear Laws.complex

theorem rule22_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hb, ⟨k, rfl⟩, -, -, -, -, -, c0, -⟩ := hc
  obtain ⟨H0, -, H1⟩ := hF
  have u0 := L.pow.ne_zero _ _ H1
  generalize I.fn .csc (d + e * x) = u at *
  have key : (b + 2 * c * u) ^ 2 = 4 * c * (a + b * u + c * u ^ 2) := by linear_combination hb
  have f0 : (4 : 𝕜) ≠ 0 := by norm_num
  have w0 : b + 2 * c * u ≠ 0 := fun h => mul_ne_zero (mul_ne_zero f0 c0) u0 (by rw [← key, h]; ring)
  rw [show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring]
  simp only [L.pow.pow_int]
  have h4 := zpow_ne_zero k f0
  have hk := zpow_ne_zero k c0
  refine ⟨⟨H0, H0, L.pow.int_defined _ _ w0⟩, ⟨⟨L.pow.int_defined _ _ f0, L.pow.int_defined _ _ c0⟩, mul_ne_zero h4 hk⟩, ?_⟩
  rw [zpow_mul, show (b + 2 * c * u) ^ (2 : ℤ) = (b + 2 * c * u) ^ 2 from zpow_ofNat _ 2, key, mul_zpow, mul_zpow]
  field_simp

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_linear Laws.real

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_linear Laws.complex

end OSR.Rubi.S4_5_9
