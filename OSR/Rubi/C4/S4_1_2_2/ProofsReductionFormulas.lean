module

public import OSR.Toolkit.IntegerPowerShift
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.2: reduction formulas with powers -/

namespace OSR.Rubi.S4_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule60_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions rule60.body rule60.result rule60.integrals := by
  refine L.reduction (derivative% rule60) rfl (by decide) fun env hc x hF => ?_
  simp only [rule60, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨n1, n2, f0, k0, b0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (d * I.sin (e + f * x)) (n + 1) ∧ P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 2) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 2) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H2 (2) (q := m + 2) (by push_cast; ring)
    simpa using this
  have t1 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have t2 : P.powDefined (a + b * I.sin (e + f * x)) (m + 2 + -1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 2 + -1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 2 + -1) (by push_cast; ring)
    simpa using this
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, H1, H2, true_and, and_true]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨d0, s0⟩ := mul_ne_zero_iff.1 a0
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rule60_fractional_real : rule60.HoldsF .real := rule60_reduction Laws.real

theorem rule60_fractional_complex : rule60.HoldsF .complex := rule60_reduction Laws.complex

theorem rule62_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  refine L.reduction (derivative% rule62) rfl (by decide) fun env hc x hF => ?_
  simp only [rule62, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨n1, n2, f0, k0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (d * I.sin (e + f * x)) (n + 2) ∧ P.pow (d * I.sin (e + f * x)) (n + 2) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := n + 2) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (d * I.sin (e + f * x)) (n + 1) ∧ P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have s2 : P.powDefined (d * I.sin (e + f * x)) (n + 2 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 2 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 2 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨d0, s0⟩ := mul_ne_zero_iff.1 a0
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rule62_fractional_real : rule62.HoldsF .real := rule62_reduction Laws.real

theorem rule62_fractional_complex : rule62.HoldsF .complex := rule62_reduction Laws.complex

theorem rule65_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals := by
  refine L.reduction (derivative% rule65) rfl (by decide) fun env hc x hF => ?_
  simp only [rule65, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨n1, n2, n3, n4, f0, k0, b0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (d * I.sin (e + f * x)) (n + 2) ∧ P.pow (d * I.sin (e + f * x)) (n + 2) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := n + 2) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (d * I.sin (e + f * x)) (n + 1) ∧ P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have s2 : P.powDefined (d * I.sin (e + f * x)) (n + 3) ∧ P.pow (d * I.sin (e + f * x)) (n + 3) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 3 := by
    have := L.pow_shift_int H1 (3) (q := n + 3) (by push_cast; ring)
    simpa using this
  have s3 : P.powDefined (d * I.sin (e + f * x)) (n + 4) ∧ P.pow (d * I.sin (e + f * x)) (n + 4) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 4 := by
    have := L.pow_shift_int H1 (4) (q := n + 4) (by push_cast; ring)
    simpa using this
  have s4 : P.powDefined (d * I.sin (e + f * x)) (n + 2 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 2 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 2 + -1) (by push_cast; ring)
    simpa using this
  have s5 : P.powDefined (d * I.sin (e + f * x)) (n + 3 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 3 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := n + 3 + -1) (by push_cast; ring)
    simpa using this
  have s6 : P.powDefined (d * I.sin (e + f * x)) (n + 4 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 4 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 3 := by
    have := L.pow_shift_int H1 (3) (q := n + 4 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2, s6.1, s6.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨d0, s0⟩ := mul_ne_zero_iff.1 a0
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rule65_fractional_real : rule65.HoldsF .real := rule65_reduction Laws.real

theorem rule65_fractional_complex : rule65.HoldsF .complex := rule65_reduction Laws.complex

end OSR.Rubi.S4_1_2_2
