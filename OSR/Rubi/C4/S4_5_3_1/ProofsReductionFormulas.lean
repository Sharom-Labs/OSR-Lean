module

public import OSR.Toolkit.IntegerPowerShift
public import OSR.Rubi.C4.S4_5_3_1.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.5.3.1: reduction formulas with powers -/

namespace OSR.Rubi.S4_5_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule16_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h2, h1, h3, n0, f0⟩ := hc
  obtain ⟨⟨⟨H0, H1⟩, -, H2⟩, -⟩ := hF
  have s0 := L.fn.csc_ne _ H0
  have ct : I.fn .cot (e + f * x) ^ 2 = I.fn .csc (e + f * x) ^ 2 - 1 := by
    rw [L.fn.cot_eq, L.fn.csc_eq]
    field_simp
    linear_combination L.fn.sq (e + f * x)
  have dc := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have ds := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have D0 : I.fnDefined .cot (e + f * x) := L.fn.cot_of _ s0
  have s0 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m + -1) ∧ P.pow (a + b * I.fn .csc (e + f * x)) (m + -1) = P.pow (a + b * I.fn .csc (e + f * x)) (m) * (a + b * I.fn .csc (e + f * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (d * I.fn .csc (e + f * x)) (n + -1) ∧ P.pow (d * I.fn .csc (e + f * x)) (n + -1) = P.pow (d * I.fn .csc (e + f * x)) (n) * (d * I.fn .csc (e + f * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [s0.1, s0.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (a + b * I.fn .csc (e + f * x)) m = X
  generalize P.pow (d * I.fn .csc (e + f * x)) n = Y
  simp only [H0, D0, dc, ds, implies_true, true_and, and_true]
  generalize I.fn .csc (e + f * x) = S at *
  generalize I.fn .cot (e + f * x) = C at *
  have a00 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact a0 (by rw [b0]; ring)
  obtain ⟨d0, S0⟩ := mul_ne_zero_iff.1 a1
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or]; tauto, ?_⟩
  obtain rfl : m = -n - 1 := by linear_combination h1
  obtain rfl | rfl : b = a ∨ b = -a := sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination -h2)
  · have hB : B * n = A * (-n - 1) := mul_left_cancel₀ a00 (by linear_combination -h3)
    field_simp
    grind
  · have hB : B * n = -A * (-n - 1) := mul_left_cancel₀ a00 (by linear_combination h3)
    field_simp
    grind

theorem rule16_fractional_real : rule16.HoldsF .real := (rule16_reduction Laws.real).noIntegrals

theorem rule16_fractional_complex : rule16.HoldsF .complex := (rule16_reduction Laws.complex).noIntegrals

end OSR.Rubi.S4_5_3_1
