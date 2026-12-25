module

public import OSR.Toolkit.IntegerPowerShift
public import OSR.Rubi.C4.S4_7_4.Stated
public import OSR.Rubi.C4.S4_7_4.StatedReductionFormulas
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.7.4: reduction formulas with powers of a sine of twice the angle -/

namespace OSR.Rubi.S4_7_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule34_corrected_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34_corrected.conditions rule34_corrected.body rule34_corrected.result rule34_corrected.integrals := by
  refine L.reduction (derivative% rule34_corrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1, h3⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.cos (a + b * x)) (m + -1 * 1) ∧ P.pow (e * I.cos (a + b * x)) (m + -1 * 1) = P.pow (e * I.cos (a + b * x)) (m) * (e * I.cos (a + b * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1 * 1) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (e * I.cos (a + b * x)) (m + -1 * 1 + -1) ∧ P.pow (e * I.cos (a + b * x)) (m + -1 * 1 + -1) = P.pow (e * I.cos (a + b * x)) (m) * (e * I.cos (a + b * x)) ^ (-2 : ℤ) := by
    have := L.pow_shift_int H1 (-2) (q := m + -1 * 1 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.sin (a + b * x)) (n + 1) ∧ P.pow (f * I.sin (a + b * x)) (n + 1) = P.pow (f * I.sin (a + b * x)) (n) * (f * I.sin (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  simp only [w0, s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, r0.1, r0.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.cos (a + b * x)) m = X0
  generalize P.pow (f * I.sin (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  obtain rfl : p = 1 - m := by linear_combination h3
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rule34_corrected_v2fractional_real : CRule.HoldsFX rule34_corrected.heads rule34_corrected .real :=
  ⟨by simp [Supported, rule34_corrected.heads], fun E _ => (rule34_corrected_reduction (Laws.realWith E)).noIntegrals⟩

theorem rule34_corrected_v2fractional_complex : CRule.HoldsFX rule34_corrected.heads rule34_corrected .complex :=
  ⟨by simp [Supported, rule34_corrected.heads], fun E _ => (rule34_corrected_reduction (Laws.complexWith E)).noIntegrals⟩

theorem rule35_corrected_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35_corrected.conditions rule35_corrected.body rule35_corrected.result rule35_corrected.integrals := by
  refine L.reduction (derivative% rule35_corrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1, h3⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.sin (a + b * x)) (m + -1 * 1) ∧ P.pow (e * I.sin (a + b * x)) (m + -1 * 1) = P.pow (e * I.sin (a + b * x)) (m) * (e * I.sin (a + b * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1 * 1) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (e * I.sin (a + b * x)) (m + -1 * 1 + -1) ∧ P.pow (e * I.sin (a + b * x)) (m + -1 * 1 + -1) = P.pow (e * I.sin (a + b * x)) (m) * (e * I.sin (a + b * x)) ^ (-2 : ℤ) := by
    have := L.pow_shift_int H1 (-2) (q := m + -1 * 1 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.cos (a + b * x)) (n + 1) ∧ P.pow (f * I.cos (a + b * x)) (n + 1) = P.pow (f * I.cos (a + b * x)) (n) * (f * I.cos (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  simp only [w0, s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, r0.1, r0.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.sin (a + b * x)) m = X0
  generalize P.pow (f * I.cos (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  obtain rfl : p = 1 - m := by linear_combination h3
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rule35_corrected_v2fractional_real : CRule.HoldsFX rule35_corrected.heads rule35_corrected .real :=
  ⟨by simp [Supported, rule35_corrected.heads], fun E _ => (rule35_corrected_reduction (Laws.realWith E)).noIntegrals⟩

theorem rule35_corrected_v2fractional_complex : CRule.HoldsFX rule35_corrected.heads rule35_corrected .complex :=
  ⟨by simp [Supported, rule35_corrected.heads], fun E _ => (rule35_corrected_reduction (Laws.complexWith E)).noIntegrals⟩

theorem rule47_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.reduction (derivative% rule47) rfl (by decide) fun env hc x hF => ?_
  simp only [rule47, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.cos (a + b * x)) (m + 1) ∧ P.pow (e * I.cos (a + b * x)) (m + 1) = P.pow (e * I.cos (a + b * x)) (m) * (e * I.cos (a + b * x)) := by
    have := L.pow_shift_int H1 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.sin (a + b * x)) (n + 1) ∧ P.pow (f * I.sin (a + b * x)) (n + 1) = P.pow (f * I.sin (a + b * x)) (n) * (f * I.sin (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have t1 : P.powDefined (f * I.sin (a + b * x)) (n + -1 * 1) ∧ P.pow (f * I.sin (a + b * x)) (n + -1 * 1) = P.pow (f * I.sin (a + b * x)) (n) * (f * I.sin (a + b * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1 * 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + 1) ∧ P.pow (g * I.sin (c + d * x)) (p + 1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x)) := by
    have := L.pow_shift_int H3 (1) (q := p + 1) (by push_cast; ring)
    simpa using this
  have r1 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  simp only [w0, w1, s0.1, s0.2, t0.1, t0.2, t1.1, t1.2, r0.1, r0.2, r1.1, r1.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.cos (a + b * x)) m = X0
  generalize P.pow (f * I.sin (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rule47_fractional_real : rule47.HoldsF .real := rule47_reduction Laws.real

theorem rule47_fractional_complex : rule47.HoldsF .complex := rule47_reduction Laws.complex

theorem rule48_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.reduction (derivative% rule48) rfl (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, ⟨b0, h2⟩, n1⟩ := hc
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hcd : c + d * x = 2 * (a + b * x) := by
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have s0 : P.powDefined (e * I.sin (a + b * x)) (m + 1) ∧ P.pow (e * I.sin (a + b * x)) (m + 1) = P.pow (e * I.sin (a + b * x)) (m) * (e * I.sin (a + b * x)) := by
    have := L.pow_shift_int H1 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (f * I.cos (a + b * x)) (n + 1) ∧ P.pow (f * I.cos (a + b * x)) (n + 1) = P.pow (f * I.cos (a + b * x)) (n) * (f * I.cos (a + b * x)) := by
    have := L.pow_shift_int H2 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have t1 : P.powDefined (f * I.cos (a + b * x)) (n + -1 * 1) ∧ P.pow (f * I.cos (a + b * x)) (n + -1 * 1) = P.pow (f * I.cos (a + b * x)) (n) * (f * I.cos (a + b * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1 * 1) (by push_cast; ring)
    simpa using this
  have r0 : P.powDefined (g * I.sin (c + d * x)) (p + 1) ∧ P.pow (g * I.sin (c + d * x)) (p + 1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x)) := by
    have := L.pow_shift_int H3 (1) (q := p + 1) (by push_cast; ring)
    simpa using this
  have r1 : P.powDefined (g * I.sin (c + d * x)) (p + -1) ∧ P.pow (g * I.sin (c + d * x)) (p + -1) = P.pow (g * I.sin (c + d * x)) (p) * (g * I.sin (c + d * x))⁻¹ := by
    have := L.pow_shift_int H3 (-1) (q := p + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2; have a2 := L.pow.ne_zero _ _ H3
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  simp only [w0, w1, s0.1, s0.2, t0.1, t0.2, t1.1, t1.2, r0.1, r0.2, r1.1, r1.2, H1, H2, H3, true_and]
  obtain ⟨e0, u0⟩ := mul_ne_zero_iff.1 a0; obtain ⟨f0, v0⟩ := mul_ne_zero_iff.1 a1; obtain ⟨g0, y0⟩ := mul_ne_zero_iff.1 a2
  have sq := L.fn.sq (a + b * x)
  have hs : I.sin (c + d * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) := by rw [hcd, L.fn.sin_two]
  have hc2 : I.cos (c + d * x) = 1 - 2 * I.sin (a + b * x) ^ 2 := by rw [hcd, L.fn.cos_two]
  generalize P.pow (e * I.sin (a + b * x)) m = X0
  generalize P.pow (f * I.cos (a + b * x)) n = X1
  generalize P.pow (g * I.sin (c + d * x)) p = X2
  rw [hs] at y0 ⊢
  rw [hc2]
  generalize I.sin (a + b * x) = S at *
  generalize I.cos (a + b * x) = C at *
  subst hd
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]; tauto, ?_⟩
  field_simp
  grind

theorem rule48_fractional_real : rule48.HoldsF .real := rule48_reduction Laws.real

theorem rule48_fractional_complex : rule48.HoldsF .complex := rule48_reduction Laws.complex

end OSR.Rubi.S4_7_4
