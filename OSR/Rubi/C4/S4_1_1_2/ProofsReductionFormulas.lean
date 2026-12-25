module

public import OSR.Toolkit.IntegerPowerShift
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.1.2: reduction formulas with powers -/

namespace OSR.Rubi.S4_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule34_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "I2" = I2, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨n0, n1, f0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (g * I.cos (e + f * x)) (p + 2) ∧ P.pow (g * I.cos (e + f * x)) (p + 2) = P.pow (g * I.cos (e + f * x)) (p) * (g * I.cos (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := p + 2) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (g * I.cos (e + f * x)) (p + 1) ∧ P.pow (g * I.cos (e + f * x)) (p + 1) = P.pow (g * I.cos (e + f * x)) (p) * (g * I.cos (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := p + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have w0 : (p + 1 + -1 : 𝕜) = p := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (g * I.cos (e + f * x)) p = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨g0, c0⟩ := mul_ne_zero_iff.1 a0
  have hS : 1 + -1 * S ≠ 0 := fun h => c0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq + (1 + S) * h))
  have n0p : a + -b ≠ 0 := fun h => n0 (by linear_combination h)
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or, neg_mul, one_mul] at *; tauto, ?_⟩
  have q2 : C ^ 2 = (1 + -1 * S) * (1 + S) := by linear_combination sq
  field_simp
  grind

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_reduction Laws.complex

end OSR.Rubi.S4_1_1_2
