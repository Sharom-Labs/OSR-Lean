module

public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.7: 1 + sin and 1 - sin as squares of a sine or cosine of half the angle, over ℝ and ℂ -/

namespace OSR.Rubi.S4_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem quarter_real : (∀ u, Interp.real.cos (-u) = Interp.real.cos u ∧ Interp.real.sin (-u) = -Interp.real.sin u) ∧
    ∃ k : ℝ, 2 * k ^ 2 = 1 ∧ Interp.real.cos (Interp.real.pi * 4⁻¹) = k ∧ Interp.real.sin (Interp.real.pi * 4⁻¹) = k :=
  ⟨fun u => ⟨Real.cos_neg u, Real.sin_neg u⟩, √2 / 2, by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    Real.cos_pi_div_four, Real.sin_pi_div_four⟩

theorem quarter_complex : (∀ u, Interp.complex.cos (-u) = Interp.complex.cos u ∧ Interp.complex.sin (-u) = -Interp.complex.sin u) ∧
    ∃ k : ℂ, 2 * k ^ 2 = 1 ∧ Interp.complex.cos (Interp.complex.pi * 4⁻¹) = k ∧ Interp.complex.sin (Interp.complex.pi * 4⁻¹) = k := by
  obtain ⟨-, k, h1, h2, h3⟩ := quarter_real
  refine ⟨fun u => ⟨Complex.cos_neg u, Complex.sin_neg u⟩, (k : ℂ), by exact_mod_cast h1, ?_, ?_⟩
  · rw [← h2]
    change Complex.cos ((Real.pi : ℂ) * 4⁻¹) = ((Real.cos (Real.pi * 4⁻¹) : ℝ) : ℂ)
    push_cast
    rfl
  · rw [← h3]
    change Complex.sin ((Real.pi : ℂ) * 4⁻¹) = ((Real.sin (Real.pi * 4⁻¹) : ℝ) : ℂ)
    push_cast
    rfl

theorem rule27_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u ∧ I.sin (-u) = -I.sin u)
    (hk : ∃ k : 𝕜, 2 * k ^ 2 = 1 ∧ I.cos (I.pi * 4⁻¹) = k ∧ I.sin (I.pi * 4⁻¹) = k) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨h1, ⟨j, rfl⟩, -, -, -, f0, g0, -⟩ := hc
  obtain ⟨hF1, hB⟩ := hF
  have hB0 := L.pow.ne_zero _ _ hB
  obtain ⟨k, k1, k2, k3⟩ := hk
  have q := L.fn.sq ((d + e * x) * 2⁻¹)
  have s2 := L.fn.sin_two ((d + e * x) * 2⁻¹)
  rw [show 2 * ((d + e * x) * 2⁻¹) = d + e * x by ring] at s2
  have key : f + g * I.sin (d + e * x) = 2 * f * I.cos (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rcases mul_eq_zero.1 (show (f - g) * (f + g) = 0 by linear_combination h1) with h | h
    · obtain rfl : f = g := by linear_combination h
      rw [show d * 2⁻¹ + -1 * f * I.pi * (4 * f)⁻¹ + e * x * 2⁻¹ = (d + e * x) * 2⁻¹ + -(I.pi * 4⁻¹) by field_simp; ring,
        L.fn.cos_add, (hneg _).1, (hneg _).2, k2, k3, s2]
      generalize I.sin ((d + e * x) * 2⁻¹) = S at *
      generalize I.cos ((d + e * x) * 2⁻¹) = C at *
      linear_combination -f * (S + C) ^ 2 * k1 - f * q
    · obtain rfl : f = -g := by linear_combination h
      rw [show d * 2⁻¹ + -1 * -g * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹ = (d + e * x) * 2⁻¹ + I.pi * 4⁻¹ by field_simp; ring,
        L.fn.cos_add, k2, k3, s2]
      generalize I.sin ((d + e * x) * 2⁻¹) = S at *
      generalize I.cos ((d + e * x) * 2⁻¹) = C at *
      linear_combination g * (C - S) ^ 2 * k1 + g * q
  rw [key] at hB0 ⊢
  generalize I.cos (d * 2⁻¹ + -1 * f * I.pi * (4 * g)⁻¹ + e * x * 2⁻¹) = Y at *
  have hY : Y ≠ 0 := fun h => hB0 (by rw [h]; ring)
  have q1 := L.int_pow (e := 2 * (j : 𝕜)) (2 * j) hY (by push_cast; ring) rfl
  have q2 := L.int_pow (e := (j : 𝕜)) j (two_ne_zero (α := 𝕜)) rfl rfl
  have q3 := L.int_pow (e := (j : 𝕜)) j f0 rfl rfl
  have q4 := L.int_pow (e := (j : 𝕜)) j hB0 rfl rfl
  refine ⟨⟨hF1, mul_ne_zero (by norm_num) g0, q1.1⟩, ⟨q2.1, q3.1⟩, ?_⟩
  rw [q1.2, q2.2, q3.2, q4.2, mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_linear Laws.real quarter_real.1 quarter_real.2

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_linear Laws.complex quarter_complex.1 quarter_complex.2

end OSR.Rubi.S4_7_7

namespace OSR.Rubi.S4_7_7
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule33_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hneg : ∀ u, I.cos (-u) = I.cos u ∧ I.sin (-u) = -I.sin u)
    (hk : ∃ k : 𝕜, 2 * k ^ 2 = 1 ∧ I.cos (I.pi * 4⁻¹) = k ∧ I.sin (I.pi * 4⁻¹) = k) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨h1, ⟨j, rfl⟩, -, hmn, -, -, -, -, f0, g0, -⟩ := hc
  obtain rfl : n = ((-j : ℤ) : 𝕜) := by push_cast; linear_combination hmn
  obtain ⟨⟨hF1, hC⟩, hB⟩ := hF
  have hC0 := L.pow.ne_zero _ _ hC
  have hB0 := L.pow.ne_zero _ _ hB
  obtain ⟨k, k1, k2, k3⟩ := hk
  have k0 : k ≠ 0 := by rintro rfl; norm_num at k1
  have q := L.fn.sq ((d + e * x) * 2⁻¹)
  have s2 := L.fn.sin_two ((d + e * x) * 2⁻¹)
  have c2 := L.fn.cos_two ((d + e * x) * 2⁻¹)
  rw [show 2 * ((d + e * x) * 2⁻¹) = d + e * x by ring] at s2 c2
  have key : I.cos (f * I.pi * (4 * g)⁻¹ + -1 * d * 2⁻¹ + -1 * e * x * 2⁻¹) ≠ 0 ∧ I.tan (f * I.pi * (4 * g)⁻¹ + -1 * d * 2⁻¹ + -1 * e * x * 2⁻¹) * (f + g * I.sin (d + e * x)) = g * I.cos (d + e * x) := by
    rcases mul_eq_zero.1 (show (f - g) * (f + g) = 0 by linear_combination h1) with h | h
    · obtain rfl : f = g := by linear_combination h
      rw [show f * I.pi * (4 * f)⁻¹ + -1 * d * 2⁻¹ + -1 * e * x * 2⁻¹ = I.pi * 4⁻¹ + -((d + e * x) * 2⁻¹) by field_simp; ring,
        L.fn.tan_eq, L.fn.sin_add, L.fn.cos_add, (hneg _).1, (hneg _).2, k2, k3, s2, c2]
      rw [s2] at hB0
      generalize I.sin ((d + e * x) * 2⁻¹) = S at *
      generalize I.cos ((d + e * x) * 2⁻¹) = C at *
      have hn : C + S ≠ 0 := fun h => hB0 (by linear_combination f * (C + S) * h - f * q)
      have hn' : k * C - k * -S ≠ 0 := by rw [show k * C - k * -S = k * (C + S) by ring]; exact mul_ne_zero k0 hn
      refine ⟨hn', ?_⟩
      field_simp
      grind
    · obtain rfl : f = -g := by linear_combination h
      rw [show -g * I.pi * (4 * g)⁻¹ + -1 * d * 2⁻¹ + -1 * e * x * 2⁻¹ = -(I.pi * 4⁻¹ + (d + e * x) * 2⁻¹) by field_simp; ring,
        L.fn.tan_eq, (hneg _).1, (hneg _).2, L.fn.sin_add, L.fn.cos_add, k2, k3, s2, c2]
      rw [s2] at hB0
      generalize I.sin ((d + e * x) * 2⁻¹) = S at *
      generalize I.cos ((d + e * x) * 2⁻¹) = C at *
      have hn : C - S ≠ 0 := fun h => hB0 (by linear_combination -g * (C - S) * h + g * q)
      have hn' : k * C - k * S ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero k0 hn
      refine ⟨hn', ?_⟩
      field_simp
      grind
  generalize hT : I.tan (f * I.pi * (4 * g)⁻¹ + -1 * d * 2⁻¹ + -1 * e * x * 2⁻¹) = T at *
  generalize f + g * I.sin (d + e * x) = B at *
  generalize I.cos (d + e * x) = Y at *
  have hT0 : T ≠ 0 := fun h => mul_ne_zero g0 hC0 (by rw [← key.2, h, zero_mul])
  have q1 := L.int_pow (e := (j : 𝕜)) j hT0 rfl rfl
  have q2 := L.int_pow (e := ((-j : ℤ) : 𝕜)) (-j) g0 rfl rfl
  have q3 := L.int_pow (e := (j : 𝕜)) j hC0 rfl rfl
  have q4 := L.int_pow (e := ((-j : ℤ) : 𝕜)) (-j) hB0 rfl rfl
  refine ⟨⟨hF1, ⟨mul_ne_zero (by norm_num) g0, L.fn.tan_of _ key.1⟩, q1.1⟩, q2.1, ?_⟩
  rw [q1.2, q2.2, q3.2, q4.2, show T = g * Y * B⁻¹ by rw [← key.2]; field_simp, mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
  have := zpow_ne_zero j g0
  field_simp

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_linear Laws.real quarter_real.1 quarter_real.2

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_linear Laws.complex quarter_complex.1 quarter_complex.2

end OSR.Rubi.S4_7_7
