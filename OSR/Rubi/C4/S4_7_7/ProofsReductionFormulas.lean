module

public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Rubi.C4.S4_7_7.StatedReductionFormulas
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.7.7: reduction formulas for powers of a secant, cosecant, sine, or cosine times an exponential, over ℂ -/

namespace OSR.Rubi.S4_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule5_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (K : ExpBase I P) : AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.reduction_exp (derivative% rule5) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨H1, H2⟩, h1, h2, c0, b0, e0, -, -⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := I.sin (d + e * x)) (e := n + 2) (r := P.pow (I.sin (d + e * x)) n * (I.sin (d + e * x)) ^ 2) 1 (2) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.sin (d + e * x)) (e := n + 2 + -1) (r := P.pow (I.sin (d + e * x)) n * (I.sin (d + e * x))) 1 (1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.sin (d + e * x)) (e := n + 1) (r := P.pow (I.sin (d + e * x)) n * (I.sin (d + e * x))) 1 (1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.sin (d + e * x)) (e := n + 1 + -1) (r := P.pow (I.sin (d + e * x)) n) 1 0 H8 rfl
    (by push_cast; ring) (by simp only [zpow_zero, zpow_one, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := fun p => ((K.of_deriv (q := fun v => c * (a + b * v))
    ((((hasDerivAt_id x).const_mul b).const_add a).const_mul c)
    (mul_ne_zero c0 (mul_ne_zero b0 one_ne_zero)) (hN.mono fun v hv => hv.1)).2 p).1
  have n1 : n + 1 ≠ 0 := fun h => h1 (by linear_combination h)
  have n2 : n + 2 ≠ 0 := fun h => h2 (by linear_combination h)
  have n3 : e ^ 2 * (n + 1) * (n + 2) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 e0) n1) n2
  have n4 : e * (n + 1) ≠ 0 := mul_ne_zero e0 n1
  refine ⟨?_, ?_⟩
  · repeat' first | assumption | exact hp1.1 | exact hp3.1 | exact fun _ => ⟨rfl, H1, hb1p⟩ | exact fun h => absurd h (by decide) | refine ⟨?_, ?_⟩
  have hS : I.sin (d + e * x) ≠ 0 := L.pow.ne_zero _ _ H8
  have q := L.fn.sq (d + e * x)
  generalize I.ln F = X1 at *
  generalize I.sin (d + e * x) = S at *
  generalize I.cos (d + e * x) = C at *
  generalize P.pow S n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  field_simp
  grind

theorem rule5_fractional_complex : rule5.HoldsF .complex := (rule5_reduction Laws.complex (.complex .none)).noIntegrals

theorem rule6_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (K : ExpBase I P) : AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction_exp (derivative% rule6) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨H1, H2⟩, h1, h2, c0, b0, e0, -, -⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := I.cos (d + e * x)) (e := n + 2) (r := P.pow (I.cos (d + e * x)) n * (I.cos (d + e * x)) ^ 2) 1 (2) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.cos (d + e * x)) (e := n + 2 + -1) (r := P.pow (I.cos (d + e * x)) n * (I.cos (d + e * x))) 1 (1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.cos (d + e * x)) (e := n + 1) (r := P.pow (I.cos (d + e * x)) n * (I.cos (d + e * x))) 1 (1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.cos (d + e * x)) (e := n + 1 + -1) (r := P.pow (I.cos (d + e * x)) n) 1 0 H8 rfl
    (by push_cast; ring) (by simp only [zpow_zero, zpow_one, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := fun p => ((K.of_deriv (q := fun v => c * (a + b * v))
    ((((hasDerivAt_id x).const_mul b).const_add a).const_mul c)
    (mul_ne_zero c0 (mul_ne_zero b0 one_ne_zero)) (hN.mono fun v hv => hv.1)).2 p).1
  have n1 : n + 1 ≠ 0 := fun h => h1 (by linear_combination h)
  have n2 : n + 2 ≠ 0 := fun h => h2 (by linear_combination h)
  have n3 : e ^ 2 * (n + 1) * (n + 2) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 e0) n1) n2
  have n4 : e * (n + 1) ≠ 0 := mul_ne_zero e0 n1
  refine ⟨?_, ?_⟩
  · repeat' first | assumption | exact hp1.1 | exact hp3.1 | exact fun _ => ⟨rfl, H1, hb1p⟩ | exact fun h => absurd h (by decide) | refine ⟨?_, ?_⟩
  have hS : I.cos (d + e * x) ≠ 0 := L.pow.ne_zero _ _ H8
  have q := L.fn.sq (d + e * x)
  generalize I.ln F = X1 at *
  generalize I.cos (d + e * x) = S at *
  generalize I.sin (d + e * x) = C at *
  generalize P.pow S n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  field_simp
  grind

theorem rule6_fractional_complex : rule6.HoldsF .complex := (rule6_reduction Laws.complex (.complex .none)).noIntegrals

theorem rule16_corrected_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (K : ExpBase I P) : AntiderivRecHoldsF I P "x" rule16_corrected.conditions rule16_corrected.body rule16_corrected.result rule16_corrected.integrals := by
  refine L.reduction_exp (derivative% rule16_corrected) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule16_corrected, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨H1, H2⟩, h1, h2, c0, b0, e0⟩ := hc
  obtain ⟨H7, Hs, H8⟩ := hF
  have hp1 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 2) (r := P.pow (I.fn .csc (d + e * x)) n * ((I.fn .csc (d + e * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 2 + -1) (r := P.pow (I.fn .csc (d + e * x)) n * ((I.fn .csc (d + e * x)) ^ 3)⁻¹) 1 (-3) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 1) (r := P.pow (I.fn .csc (d + e * x)) n * (I.fn .csc (d + e * x))⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.fn .csc (d + e * x)) n * ((I.fn .csc (d + e * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := fun p => ((K.of_deriv (q := fun v => c * (a + b * v))
    ((((hasDerivAt_id x).const_mul b).const_add a).const_mul c)
    (mul_ne_zero c0 (mul_ne_zero b0 one_ne_zero)) (hN.mono fun v hv => hv.1)).2 p).1
  have n1 : n + -1 * 1 ≠ 0 := fun h => h1 (by linear_combination h)
  have n2 : n + -1 * 2 ≠ 0 := fun h => h2 (by linear_combination h)
  have n3 : e ^ 2 * (n + -1 * 1) * (n + -1 * 2) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 e0) n1) n2
  have n4 : e * (n + -1 * 1) ≠ 0 := mul_ne_zero e0 n1
  refine ⟨?_, ?_⟩
  · repeat' first | assumption | exact hp1.1 | exact hp3.1 | exact fun _ => FnDeriv.csc L.fn Hs rfl | exact fun _ => ⟨rfl, H1, hb1p⟩ | exact fun h => absurd h (by decide) | refine ⟨?_, ?_⟩
  have hS : I.fn .csc (d + e * x) ≠ 0 := L.pow.ne_zero _ _ H8
  have q := L.fn.sq (d + e * x)
  have hs0 := L.fn.csc_ne _ Hs
  have ec := L.fn.csc_eq (d + e * x)
  generalize P.pow (I.fn .csc (d + e * x)) n = X3 at *
  rw [ec]
  try rw [L.fn.cot_eq]
  generalize I.ln F = X1 at *
  generalize I.sin (d + e * x) = S at *
  generalize I.cos (d + e * x) = C at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  clear hN hp1 hp2 hp3 hp4 hb1p H7 Hs H8 ec H1 h1 h2
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by ring⟩
  simp only [show N + 2 + -1 * 2 = N by ring, show N + 2 + -1 * 1 = N + 1 by ring] at *
  field_simp
  first
  | linear_combination -S ^ 2 * H2 + N * e ^ 2 * (N + 1) * q
  | linear_combination X4 * X3 * (-S ^ 2 * H2 + N * e ^ 2 * (N + 1) * q)
  | grind

theorem rule16_corrected_v2fractional_complex : CRule.HoldsFX rule16_corrected.heads rule16_corrected .complex :=
  ⟨by simp [Supported, rule16_corrected.heads], fun E _ =>
    (rule16_corrected_reduction (Laws.complexWith E) (.complex E)).noIntegrals⟩

end OSR.Rubi.S4_7_7
