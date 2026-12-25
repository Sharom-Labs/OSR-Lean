module

public import OSR.Toolkit.IntegerPowerShift
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated2
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.2: integrands rewritten with integer powers -/

namespace OSR.Rubi.S4_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule9_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h1, h2, j, hj⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp : p = ((2 * j : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  have c0 := L.pow.ne_zero _ _ H1; have u0 := L.pow.ne_zero _ _ H2; have v0 := L.pow.ne_zero _ _ H3
  have sq := L.fn.sq (e + f * x)
  obtain ⟨d2, e2⟩ := L.pow_shift_int H2 j (q := m + p * 2⁻¹) (by rw [hj])
  obtain ⟨d3, e3⟩ := L.pow_shift_int H3 j (q := n + p * 2⁻¹) (by rw [hj])
  rw [e2, e3, hj, hp, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int]
  rw [hj] at d2 d3
  generalize P.pow (a + b * I.sin (e + f * x)) m = X
  generalize P.pow (c + d * I.sin (e + f * x)) n = Y
  have key : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = a * c * I.cos (e + f * x) ^ 2 := by
    have hb : b * d = -(a * c) := by
      rcases eq_or_ne b 0 with rfl | b0
      · have a0 : a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h2)
        subst a0
        ring
      · refine mul_left_cancel₀ b0 ?_
        linear_combination a * h1 - d * h2
    linear_combination I.sin (e + f * x) * h1 + I.sin (e + f * x) ^ 2 * hb - a * c * sq
  have hac : a * c ≠ 0 := fun h => mul_ne_zero u0 v0 (by rw [key, h, zero_mul])
  have a0 := left_ne_zero_of_mul hac; have cc := right_ne_zero_of_mul hac
  refine ⟨⟨d2, d3⟩, ⟨⟨L.pow.int_defined _ _ a0, L.pow.int_defined _ _ cc⟩, mul_ne_zero (zpow_ne_zero _ a0) (zpow_ne_zero _ cc)⟩, ?_⟩
  have hz := congrArg (· ^ j) key
  simp only [mul_zpow] at hz
  rw [zpow_mul, show (I.cos (e + f * x) ^ (2 : ℤ)) = I.cos (e + f * x) ^ 2 from zpow_ofNat _ 2]
  have a1 := zpow_ne_zero j a0; have c1 := zpow_ne_zero j cc
  clear key e2 e3
  generalize a + b * I.sin (e + f * x) = U at *
  generalize c + d * I.sin (e + f * x) = V at *
  field_simp
  linear_combination X * Y * hz

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_linear Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_linear Laws.complex

theorem rule40_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h2, j, hj⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp : p = ((2 * j : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hj
  have c0 := L.pow.ne_zero _ _ H1; have v0 := L.pow.ne_zero _ _ H3
  have sq := L.fn.sq (e + f * x)
  obtain ⟨d3, e3⟩ := L.pow_shift_int H3 j (q := m + p * 2⁻¹) (by rw [hj])
  have key : (a + -1 * b * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) = a ^ 2 * I.cos (e + f * x) ^ 2 := by
    linear_combination I.sin (e + f * x) ^ 2 * h2 - a ^ 2 * sq
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact v0 (by rw [b0]; ring)
  have w0 : a + -1 * b * I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul (key ▸ mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 c0))
  rw [e3, hj, hp, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int]
  rw [hj] at d3
  generalize P.pow (a + b * I.sin (e + f * x)) m = X
  generalize P.pow (d * I.sin (e + f * x)) n = Y at *
  refine ⟨⟨⟨H2, L.pow.int_defined _ _ w0⟩, d3⟩, ⟨L.pow.int_defined _ _ a0, zpow_ne_zero _ a0⟩, ?_⟩
  have hz := congrArg (· ^ j) key
  simp only [mul_zpow] at hz
  rw [zpow_mul, zpow_mul, show (I.cos (e + f * x) ^ (2 : ℤ)) = I.cos (e + f * x) ^ 2 from zpow_ofNat _ 2, show (a ^ (2 : ℤ)) = a ^ 2 from zpow_ofNat _ 2]
  have a1 := zpow_ne_zero j (pow_ne_zero 2 a0)
  clear key e3
  generalize a + -1 * b * I.sin (e + f * x) = W at *
  generalize a + b * I.sin (e + f * x) = U at *
  field_simp
  linear_combination X * Y * hz

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_linear Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex := rule40_linear Laws.complex

end OSR.Rubi.S4_1_2_2
