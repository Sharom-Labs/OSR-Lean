module

public import OSR.Toolkit.IntegerPowerShift
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.3.2.1: integrands rewritten with integer powers -/

namespace OSR.Rubi.S4_3_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule57_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨j, rfl⟩ := hc
  obtain ⟨⟨H0, H1⟩, ⟨-, T0⟩, H2⟩ := hF
  have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H2)
  have w0 := L.pow.ne_zero _ _ H1
  have hq : I.fn .cot (e + f * x) = (I.tan (e + f * x))⁻¹ := by rw [L.fn.cot_eq, L.fn.tan_eq, mul_inv, inv_inv, mul_comm]
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => T0 (by rw [L.fn.tan_eq, h, zero_mul])
  have D0 : I.fnDefined .cot (e + f * x) := L.fn.cot_of _ s0
  rw [hq]
  obtain ⟨d1, e1⟩ := L.pow_shift_int H2 (-j) (q := n + -1 * ↑j) (by push_cast; ring)
  generalize I.tan (e + f * x) = T at *
  have fr : a + b * T = (b + a * T⁻¹) * T := by field_simp; ring
  have z0 := left_ne_zero_of_mul (fr ▸ w0)
  simp only [e1, L.pow.pow_int]
  refine ⟨⟨⟨D0, L.pow.int_defined _ _ z0⟩, D0, d1⟩, L.pow.int_defined _ _ d0, ?_⟩
  rw [fr]
  clear fr
  generalize b + a * T⁻¹ = U at *
  simp only [mul_zpow, inv_zpow, zpow_neg, inv_inv, mul_inv]
  have h1 := zpow_ne_zero j d0
  have h2 := zpow_ne_zero j T0
  field_simp

theorem rule57_fractional_real : rule57.HoldsF .real := rule57_linear Laws.real

theorem rule57_fractional_complex : rule57.HoldsF .complex := rule57_linear Laws.complex

end OSR.Rubi.S4_3_2_1
