module

public import OSR.Toolkit.IntegerPowerShift
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.1: reduction formulas with powers -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule7_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, n1, f0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (a + b * I.sin (e + f * x)) (m + -1 * 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + -1 * 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1 * 1) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (a + b * I.sin (e + f * x)) (m + -1 * 1 + -1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + -1 * 1 + -1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) ^ (-2 : ℤ) := by
    have := L.pow_shift_int H1 (-2) (q := m + -1 * 1 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (c + d * I.sin (e + f * x)) (n + -1) ∧ P.pow (c + d * I.sin (e + f * x)) (n + -1) = P.pow (c + d * I.sin (e + f * x)) (n) * (c + d * I.sin (e + f * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (a + b * I.sin (e + f * x)) m = X
  generalize P.pow (c + d * I.sin (e + f * x)) n = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex

end OSR.Rubi.S4_1_2_1
