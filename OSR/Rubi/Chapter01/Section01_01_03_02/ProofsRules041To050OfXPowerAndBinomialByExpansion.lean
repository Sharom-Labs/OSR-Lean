module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- For `q = i/k` in lowest terms and an integer `q + s`: `k s` is the integer `J k - i`,. -/
private theorem denominator_times {𝕜 : Type} [RCLike 𝕜] {q : ℚ} {s : 𝕜} {J : ℤ} (h : (q : 𝕜) + s = J) :
    ((J * q.den - q.num : ℤ) : 𝕜) = q.den * s := by
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have : s = J - q := by rw [← h]; ring
  rw [this, Rat.cast_def]
  push_cast
  field_simp

/-- `x ^ (N/k)` from `x ^ m` and `x ^ N`, if `q + (m + 1)/N` is an integer and `k` is the denominator of `q`. -/
private theorem InterpretationLaws.power_over_denominator {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {q : ℚ} {x m N : 𝕜} {J : ℤ}
    (h : (q : 𝕜) + (m + 1) * N⁻¹ = J) (N0 : N ≠ 0) (hm : P.powDefined x m) (hN : P.powDefined x N) :
    P.powDefined x (N * (q.den : 𝕜)⁻¹) ∧ P.pow x (N * (q.den : 𝕜)⁻¹) ^ (q.den : ℤ) = P.pow x N ∧
      P.pow x (N * (q.den : 𝕜)⁻¹) ^ (J * q.den - q.num) = P.pow x m * x := by
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have x0 := L.pow.ne_zero _ _ hm
  have hR := denominator_times h
  have hc : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using q.reduced)
  obtain ⟨i, j, hij⟩ := hc
  have m1 := L.alg.add x m 1 hm (by simpa using L.pow.int_defined x 1 x0)
  have p1 : P.pow x 1 = x := by simpa using L.pow.pow_int x 1
  rw [p1] at m1
  have e1 := L.alg.mul_int _ _ (-i) m1.1
  have e2 := L.alg.mul_int _ _ (j + i * J) hN
  have e3 := (L.alg.add _ _ _ e1.1 e2.1).1
  have e4 : (m + 1) * ((-i : ℤ) : 𝕜) + N * ((j + i * J : ℤ) : 𝕜) = N * (q.den : 𝕜)⁻¹ := by
    have h1 : (i : 𝕜) * q.num + j * q.den = 1 := by exact_mod_cast hij
    have h2 : m + 1 = N * (((J * q.den - q.num : ℤ) : 𝕜) * (q.den : 𝕜)⁻¹) := by rw [hR]; field_simp
    rw [h2]
    push_cast
    field_simp
    linear_combination h1
  rw [e4] at e3
  refine ⟨e3, ?_, ?_⟩
  · rw [← (L.alg.mul_int _ _ _ e3).2]
    congr 1
    push_cast
    field_simp
  · rw [← (L.alg.mul_int _ _ _ e3).2, ← m1.2]
    congr 1
    rw [hR]
    field_simp

/-- `W ^ (1/k)` from `W ^ q`, for the denominator `k` of `q`. -/
private theorem InterpretationLaws.root_over_denominator {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {q : ℚ} {W : 𝕜} (J : ℤ)
    (h : P.powDefined W q) :
    P.powDefined W (q.den : 𝕜)⁻¹ ∧ P.pow W (q.den : 𝕜)⁻¹ ^ (q.den : ℤ) = W ∧
      P.pow W (q.den : 𝕜)⁻¹ ^ (J * q.den - q.num) = W ^ J * (P.pow W q)⁻¹ := by
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have h1 := PowerAlgebraLaws.root_defined L.pow L.alg h
  have r0 := L.alg.ne_zero _ _ h1
  have h2 : P.pow W (q.den : 𝕜)⁻¹ ^ (q.den : ℤ) = W := by
    rw [← (L.alg.mul_int _ _ _ h1).2]
    have : (q.den : 𝕜)⁻¹ * ((q.den : ℤ) : 𝕜) = ((1 : ℤ) : 𝕜) := by push_cast; field_simp
    rw [this, L.pow.pow_int, zpow_one]
  have h3 : P.pow W (q.den : 𝕜)⁻¹ ^ q.num = P.pow W q := by
    rw [← (L.alg.mul_int _ _ _ h1).2, Rat.cast_def]
    congr 1
    field_simp
  refine ⟨h1, h2, ?_⟩
  rw [zpow_sub₀ r0, h3, mul_comm J, zpow_mul, h2, div_eq_mul_inv]

/-- The derivative of `y = x ^ (N/k) / g`, where `g` has the logarithmic derivative `B N X / (k x W)` and `W = A + B X`. -/
private theorem InterpretationLaws.quotient_deriv {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {g : 𝕜 → 𝕜} {x N k A B X W : 𝕜}
    (h : P.powDefined x (N * k⁻¹)) (hg : HasStrictDerivAt g (g x * (B * N * X * (k * x * W)⁻¹)) x) (g0 : g x ≠ 0) (k0 : k ≠ 0)
    (hW : W = A + B * X) (W0 : W ≠ 0) :
    HasStrictDerivAt (fun v => P.pow v (N * k⁻¹) * (g v)⁻¹) (P.pow x (N * k⁻¹) * (g x)⁻¹ * (N * A * (k * x * W)⁻¹)) x := by
  have x0 := L.pow.ne_zero _ _ h
  refine ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id x) h).fun_mul ((hasStrictDerivAt_inv g0).comp x hg)).congr_deriv ?_
  simp only [id, Function.comp]
  have hA : A = W - B * X := by rw [hW]; ring
  rw [hA]
  field_simp
  ring

/-- The integrand of the substitution `y = x ^ (N/k) / W ^ (1/k)`. -/
private theorem quotient_integrand {𝕜 : Type} [Field 𝕜] {M F A B N k x X W Y T : 𝕜} {J : ℤ} (A0 : A ≠ 0) (N0 : N ≠ 0) (k0 : k ≠ 0) (x0 : x ≠ 0)
    (W0 : W ≠ 0) (hW : W = A + B * X) (hT : T * Y = M * x * (W ^ J)⁻¹ * F) :
    1 + -1 * B * (X * W⁻¹) ≠ 0 ∧
      M * F = k * A ^ J * N⁻¹ * (T * ((1 + -1 * B * (X * W⁻¹)) ^ (J + 1))⁻¹ * (Y * (N * A * (k * x * W)⁻¹))) := by
  have e : 1 + -1 * B * (X * W⁻¹) = A * W⁻¹ := by
    have hA : A = W - B * X := by rw [hW]; ring
    rw [hA]; field_simp; ring
  rw [e]
  refine ⟨mul_ne_zero A0 (inv_ne_zero W0), ?_⟩
  have : k * A ^ J * N⁻¹ * (T * ((A * W⁻¹) ^ (J + 1))⁻¹ * (Y * (N * A * (k * x * W)⁻¹))) =
      k * A ^ J * N⁻¹ * ((T * Y) * ((A * W⁻¹) ^ (J + 1))⁻¹ * (N * A * (k * x * W)⁻¹)) := by ring
  rw [this, hT, mul_zpow, inv_zpow, zpow_add_one₀ A0, zpow_add_one₀ W0]
  have a := zpow_ne_zero J A0
  have w := zpow_ne_zero J W0
  field_simp

/-- The powers of `y = x ^ (N/k) / g` for the denominator `k` of `q`, where `g ^ k = W`. -/
private theorem InterpretationLaws.quotient_powers {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {q : ℚ} {x m N g W F : 𝕜} {J : ℤ}
    (h : (q : 𝕜) + (m + 1) * N⁻¹ = J) (N0 : N ≠ 0) (hm : P.powDefined x m) (hN : P.powDefined x N) (g0 : g ≠ 0)
    (g1 : g ^ (q.den : ℤ) = W) (g2 : g ^ (J * q.den - q.num) = W ^ J * F⁻¹) :
    P.powDefined (P.pow x (N * (q.den : 𝕜)⁻¹) * g⁻¹) q.den ∧ P.pow (P.pow x (N * (q.den : 𝕜)⁻¹) * g⁻¹) q.den = P.pow x N * W⁻¹ ∧
      P.powDefined (P.pow x (N * (q.den : 𝕜)⁻¹) * g⁻¹) (q.den * ((m + 1) * N⁻¹) + -1 * 1) ∧
      P.pow (P.pow x (N * (q.den : 𝕜)⁻¹) * g⁻¹) (q.den * ((m + 1) * N⁻¹) + -1 * 1) * (P.pow x (N * (q.den : 𝕜)⁻¹) * g⁻¹) =
        P.pow x m * x * (W ^ J)⁻¹ * F := by
  obtain ⟨h1, h2, h3⟩ := L.power_over_denominator h N0 hm hN
  have y0 : P.pow x (N * (q.den : 𝕜)⁻¹) * g⁻¹ ≠ 0 := mul_ne_zero (L.alg.ne_zero _ _ h1) (inv_ne_zero g0)
  have e1 : (q.den : 𝕜) = ((q.den : ℤ) : 𝕜) := by push_cast; rfl
  have e2 : (q.den : 𝕜) * ((m + 1) * N⁻¹) + -1 * 1 = ((J * q.den - q.num - 1 : ℤ) : 𝕜) := by
    rw [Int.cast_sub, denominator_times h]; push_cast; ring
  rw [e2]
  refine ⟨?_, ?_, L.pow.int_defined _ _ y0, ?_⟩
  · have := L.pow.int_defined _ (q.den : ℤ) y0
    rwa [← e1] at this
  · have := L.pow.pow_int (P.pow x (N * (q.den : 𝕜)⁻¹) * g⁻¹) (q.den : ℤ)
    rw [← e1] at this
    rw [this, mul_zpow, h2, inv_zpow, g1]
  · rw [L.pow.pow_int, zpow_sub_one₀ y0, inv_mul_cancel_right₀ y0, mul_zpow, h3, inv_zpow, g2, mul_inv, inv_inv]
    ring

/-- As `InterpretationLaws.quotient_powers`, over ℝ for `x > 0` and every `k ≠ 0`. -/
private theorem quotient_powers_real (E : HeadInterpretation ℝ) {x m N g W F k s w : ℝ} (hs : s = (m + 1) * N⁻¹) (N0 : N ≠ 0) (k0 : k ≠ 0) (x0 : 0 < x) (g0 : 0 < g)
    (g1 : g ^ k = W) (g2 : g ^ (k * s) = w * F⁻¹) :
    let P := PowerExtension.realWithHeads E
    P.powDefined (P.pow x (N * k⁻¹) * g⁻¹) k ∧ P.pow (P.pow x (N * k⁻¹) * g⁻¹) k = P.pow x N * W⁻¹ ∧
      P.powDefined (P.pow x (N * k⁻¹) * g⁻¹) (k * s + -1 * 1) ∧
      P.pow (P.pow x (N * k⁻¹) * g⁻¹) (k * s + -1 * 1) * (P.pow x (N * k⁻¹) * g⁻¹) = P.pow x m * x * (w)⁻¹ * F := by
  have x1 := Real.rpow_pos_of_pos x0 (N * k⁻¹)
  have y0 : 0 < x ^ (N * k⁻¹) * g⁻¹ := mul_pos x1 (inv_pos.2 g0)
  refine ⟨.inl y0, ?_, .inl y0, ?_⟩
  · change (x ^ (N * k⁻¹) * g⁻¹) ^ k = x ^ N * W⁻¹
    rw [Real.mul_rpow x1.le (inv_pos.2 g0).le, ← Real.rpow_mul x0.le, Real.inv_rpow g0.le, g1, inv_mul_cancel_right₀ k0]
  · change (x ^ (N * k⁻¹) * g⁻¹) ^ (k * s + -1 * 1) * (x ^ (N * k⁻¹) * g⁻¹) = x ^ m * x * (w)⁻¹ * F
    have e : (x ^ (N * k⁻¹) * g⁻¹) ^ (k * s + -1 * 1) * (x ^ (N * k⁻¹) * g⁻¹) = (x ^ (N * k⁻¹) * g⁻¹) ^ (k * s) := by
      rw [show k * s + -1 * 1 = k * s - 1 by ring, Real.rpow_sub_one y0.ne', div_mul_cancel₀ _ y0.ne']
    have e' : N * k⁻¹ * (k * s) = m + 1 := by rw [hs]; field_simp
    rw [e, Real.mul_rpow x1.le (inv_pos.2 g0).le, ← Real.rpow_mul x0.le, Real.inv_rpow g0.le, g2, e', Real.rpow_add_one x0.ne', mul_inv, inv_inv]
    ring

/-- `W ^ (1/k)` over ℝ for `W > 0`. -/
private theorem root_powers_real {W p k s : ℝ} {J : ℤ} (hs : p + s = J) (k0 : k ≠ 0) (W0 : 0 < W) :
    (W ^ (1 * k⁻¹)) ^ k = W ∧ (W ^ (1 * k⁻¹)) ^ (k * s) = W ^ J * (W ^ p)⁻¹ := by
  rw [← Real.rpow_mul W0.le, ← Real.rpow_mul W0.le]
  refine ⟨by rw [one_mul, inv_mul_cancel₀ k0, Real.rpow_one], ?_⟩
  rw [show 1 * k⁻¹ * (k * s) = J - p by rw [← hs]; field_simp; ring, Real.rpow_sub W0, Real.rpow_intCast, div_eq_mul_inv]

/-- If `p` is irrational and `p + (m + 1)/N` an integer, then `x ^ m` and `x ^ n` (with `N = c n`, `c` rational) have values only for `x > 0`. -/
private theorem pos_of_irrational (E : HeadInterpretation ℝ) {x m n p : ℝ} {c : ℚ} {J : ℤ} (hp : ¬∃ q : ℚ, p = q) (h : p + (m + 1) * (c * n)⁻¹ = J)
    (hm : (PowerExtension.realWithHeads E).powDefined x m) (hn : (PowerExtension.realWithHeads E).powDefined x n) : 0 < x := by
  rcases hm with hm | ⟨-, i, hi⟩
  · exact hm
  rcases hn with hn | ⟨-, j, hj⟩
  · exact hn
  refine absurd ⟨J - (i + 1) * (c * j)⁻¹, ?_⟩ hp
  push_cast
  rw [← hi, ← hj, ← h]
  ring

private theorem base_pos_of_irrational (E : HeadInterpretation ℝ) {x p : ℝ} (hp : ¬∃ q : ℚ, p = q) (h : (PowerExtension.realWithHeads E).powDefined x p) : 0 < x := by
  rcases h with h | ⟨-, i, hi⟩
  · exact h
  · exact absurd ⟨i, by push_cast; exact hi⟩ hp

end OSR.Toolkit

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.conditions rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.body rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.result rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, -, H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  exact ⟨H3, H4, H5⟩

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads], fun E _ => rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads], fun E _ => rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule041XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body rubi01_01_03_02Rule041XPowerOverBinomialExpansion.result rubi01_01_03_02Rule041XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule041XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, -, ⟨j, rfl⟩, -, -, ⟨⟨-, hab⟩, hrt⟩, ⟨hs, hs0⟩, ha, hb, -⟩ := hc
  have hab0 : a * b⁻¹ ≠ 0 := fun h =>
    hrt (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ hab, h]))
  obtain ⟨h0, h1, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.root_pow _ 4⁻¹ hab hab0
  have h4 := L.root_power_pow_eq_self h3 4 (by norm_num)
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := n * 4⁻¹) k hx hk rfl
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := n * 2⁻¹) (r := (x ^ k) ^ (2 : ℕ)) (k * 2) hx
    (by push_cast; linear_combination 2 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := n) (r := (x ^ k) ^ 4) (k * 4) hx
    (by push_cast; linear_combination 4 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have h5 := L.rootDefined_ofNat 2
  have h6 := L.root_sq _ h5
  have h7 := L.pow_ne h3
  have hq := L.root_ne_zero h5 two_ne_zero
  have hy := zpow_ne_zero k hx
  have h8 : a = b * P.pow (a * b⁻¹) 4⁻¹ ^ 4 := by rw [h4]; field_simp
  have p5 := L.pow_eq_of_zpow_eq (v := x) (e := (j : 𝕜) + -1 * n * 4⁻¹) (r := x ^ j * (x ^ k)⁻¹) (j - k) hx
    (by push_cast; linear_combination -hk) (by rw [zpow_sub₀ hx, div_eq_mul_inv])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := (j : 𝕜)) j hx rfl rfl
  rw [p4.2] at h2
  rw [p1.2, p2.2, p4.2, p5.2, p6.2]
  generalize I.ext.fn "s" [a, b] = s at *
  generalize P.pow (a * b⁻¹) 4⁻¹ = r at *
  generalize I.root 2 2 = q at *
  generalize x ^ k = y at *
  have key : ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b = s ^ 4 * (a + b * y ^ 4) := by
    linear_combination -b * (s * r) ^ 2 * (s * y) ^ 2 * h6 - s ^ 4 * h8
  have h9 := left_ne_zero_of_mul (key ▸ mul_ne_zero (pow_ne_zero 4 hs0) h2)
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 h9
  have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq) hb) (mul_ne_zero hs0 h7)
  refine ⟨⟨⟨p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h10⟩,
    p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h11⟩,
    ⟨⟨hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, ?_⟩
  have e2 : a + b * y ^ 4 = ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b / s ^ 4 := by
    rw [key]; field_simp
  rw [e2]
  generalize eA : (s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2 = A at *
  generalize eB : (s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2 = B at *
  generalize x ^ j = z at *
  field_simp
  subst eA eB
  ring

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule041XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule041XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

/-- RUBI 1.1.3.2 #99, with b a^(-1) > 0. -/
def rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 4)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.pow (.var "x") (.int 4)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201077
  description := "RUBI 1.1.3.2 #99"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#99"

/-- The heads `rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads : List HeadSemantics := rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansion.heads

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.conditions rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.body rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.result rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨hs, hs0⟩, ha, -, -, hab⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.powDefined_of_pos (p := 3⁻¹) hab
  have h7 := L.pow_ne h3
  have hd : 2 * (I.ext.fn "s" [b, a] * P.pow (b * a⁻¹) 3⁻¹) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero hs0 h7))
  refine ⟨⟨⟨h1, h2⟩, ⟨⟨L.rootDefined_ofNat 3, hs⟩, hs, ha, Or.inr h3⟩, h1, h2⟩,
    ⟨⟨⟨L.rootDefined_ofNat 3, hs⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ?_⟩
  generalize I.ext.fn "s" [b, a] = s at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = r at *
  generalize I.root 3 2 = q at *
  generalize I.root (a + b * x ^ 6) 2 = X at *
  field_simp
  ring


theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansion.heads],
      fun E _ => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansion.heads],
      fun E _ => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

/-- Instance: `a = b = n = 1`, `m = p = -1/2`, and `k(-1/2) = 2`, near `x = 1/2`. -/
theorem rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  have hD := hE Heads.denominator (by simp [rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution.heads]) _ rfl
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨⟨N0, J, hJ⟩, -, -, ⟨kd, k0⟩, hk, -, a0, -, -, -⟩ := hc
  generalize hκ : (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = κ at *
  have n0 := N0
  have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ (a + b * ((PowerExtension.realWithHeads E).pow v (n))) ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined v (n * κ⁻¹) ∧ (PowerExtension.realWithHeads E).powDefined (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹) ∧
      ((PowerExtension.realWithHeads E).powDefined (((PowerExtension.realWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ) ∧ ((PowerExtension.realWithHeads E).pow (((PowerExtension.realWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ)) = ((PowerExtension.realWithHeads E).pow v (n)) * (a + b * ((PowerExtension.realWithHeads E).pow v (n)))⁻¹ ∧ (PowerExtension.realWithHeads E).powDefined (((PowerExtension.realWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ * ((m + 1) * n⁻¹) + -1 * 1) ∧
        ((PowerExtension.realWithHeads E).pow (((PowerExtension.realWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ * ((m + 1) * n⁻¹) + -1 * 1)) * (((PowerExtension.realWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) = ((PowerExtension.realWithHeads E).pow v (m)) * v * ((a + b * ((PowerExtension.realWithHeads E).pow v (n))) ^ J)⁻¹ * ((PowerExtension.realWithHeads E).pow (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (p))) := by
    filter_upwards [hF] with v ⟨hm, hn, hp⟩
    rcases hk with hk | ⟨-, hd, hk⟩
    · have v0 := pos_of_irrational E (c := 1) hk (by simpa using hJ) hm hn
      have w1 := base_pos_of_irrational E hk hp
      obtain ⟨g1, g2⟩ := root_powers_real hJ k0 w1
      exact ⟨v0.ne', w1.ne', .inl v0, .inl w1, quotient_powers_real E rfl N0 k0 v0 (Real.rpow_pos_of_pos w1 _) g1 g2⟩
    · obtain ⟨q, rfl⟩ := (hD _).2.1 hd
      have hk : κ = (q.den : ℝ) := by
        refine hk.trans ((hD _).1.trans ?_); simp [Heads.ratValue?_cast]
      subst hk
      simp only [one_mul]
      obtain ⟨r1, r2, r3⟩ := L.root_over_denominator J hp
      exact ⟨L.pow.ne_zero _ _ hm, L.pow.ne_zero _ _ hp, (L.power_over_denominator hJ N0 hm hn).1, r1, L.quotient_powers hJ N0 hm hn (L.alg.ne_zero _ _ r1) r2 r3⟩
  have pa : (PowerExtension.realWithHeads E).powDefined a (p + (m + 1) * n⁻¹) ∧ (PowerExtension.realWithHeads E).pow a (p + (m + 1) * n⁻¹) = a ^ J := by
    rw [hJ]; exact ⟨L.pow.int_defined _ _ a0, L.pow.pow_int _ _⟩
  have p1 : ∀ u, u ≠ 0 → (PowerExtension.realWithHeads E).powDefined u (p + (m + 1) * n⁻¹ + 1) ∧ (PowerExtension.realWithHeads E).pow u (p + (m + 1) * n⁻¹ + 1) = u ^ (J + 1) := fun u hu => by
    rw [hJ, show (J : ℝ) + 1 = ((J + 1 : ℤ) : ℝ) by push_cast; rfl]
    exact ⟨L.pow.int_defined _ _ hu, L.pow.pow_int _ _⟩
  refine ⟨κ * a ^ J * (n)⁻¹, fun v => (((PowerExtension.realWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a + b * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) * (n * a * (κ * v * (a + b * ((PowerExtension.realWithHeads E).pow v (n))))⁻¹), ?_⟩
  filter_upwards [hF, key] with v ⟨hm, hn, hp⟩ ⟨v0, w1, d1, d2, d3, e3, d4, e4⟩
  have hW1 : HasStrictDerivAt (fun w => a + b * (PowerExtension.realWithHeads E).pow w n) (b * (n * ((PowerExtension.realWithHeads E).pow v (n)) / v)) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b).const_add a).congr_deriv (by simp only [id]; ring)
  have g0 := L.alg.ne_zero _ _ d2
  have W0 := w1
  have dy := L.quotient_deriv (A := a) (B := b) (X := ((PowerExtension.realWithHeads E).pow v (n))) (W := (a + b * ((PowerExtension.realWithHeads E).pow v (n)))) (k := κ) (N := n) (g := fun w => (PowerExtension.realWithHeads E).pow (a + b * (PowerExtension.realWithHeads E).pow w n) (1 * κ⁻¹)) d1
    ((hasStrictDerivAt_powerExtension_comp L.pow hW1 d2).congr_deriv (by field_simp)) g0 k0 rfl W0
  obtain ⟨z0, e5⟩ := quotient_integrand (J := J) a0 N0 k0 v0 W0 rfl e4
  have yp := mul_ne_zero (mul_ne_zero (L.alg.ne_zero _ _ d1) (inv_ne_zero g0)) (mul_ne_zero (mul_ne_zero N0 a0) (inv_ne_zero (mul_ne_zero (mul_ne_zero k0 v0) W0)))
  refine ⟨⟨?_, dy, yp⟩, ⟨?_, by rw [pa.2]⟩, ?_, ?_⟩
  · simp only [kd, k0, hn, d1, d2, g0, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, pa.1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, d3, d4, e3, z0, (p1 _ z0).1, L.alg.ne_zero _ _ (p1 _ z0).1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · rw [e3, (p1 _ z0).2]
    exact e5

/-- Instance: `a1 = a2 = b1 = 1`, `b2 = -1`, `m = 1`, `n = 2`, `p = -1/2`, and
`k(-1/2) = 2`, near `x = 1/2`. -/
theorem rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  have hD := hE Heads.denominator (by simp [rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hab, ⟨N0, J, hJ⟩, -, -, ⟨kd, k0⟩, hk, -, a1n, -, -, -, a2n, -⟩ := hc
  generalize hκ : (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = κ at *
  have n0 : n ≠ 0 := right_ne_zero_of_mul N0
  have a0 := mul_ne_zero a1n a2n
  have hsq : ∀ v, (PowerExtension.realWithHeads E).powDefined v (n) → (PowerExtension.realWithHeads E).powDefined v (2 * n) ∧ ((PowerExtension.realWithHeads E).pow v (2 * n)) = ((PowerExtension.realWithHeads E).pow v (n)) ^ 2 := fun v h => by
    have := L.alg.mul_int v n 2 h
    rw [mul_comm 2 n]
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) ≠ 0 ∧ (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined v (2 * n * κ⁻¹) ∧ (PowerExtension.realWithHeads E).powDefined (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹) ∧ (PowerExtension.realWithHeads E).powDefined (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹) ∧
      ((PowerExtension.realWithHeads E).powDefined (((PowerExtension.realWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ) ∧ ((PowerExtension.realWithHeads E).pow (((PowerExtension.realWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ)) = ((PowerExtension.realWithHeads E).pow v (2 * n)) * ((a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))))⁻¹ ∧ (PowerExtension.realWithHeads E).powDefined (((PowerExtension.realWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ * ((m + 1) * (2 * n)⁻¹) + -1 * 1) ∧
        ((PowerExtension.realWithHeads E).pow (((PowerExtension.realWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ * ((m + 1) * (2 * n)⁻¹) + -1 * 1)) * (((PowerExtension.realWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) = ((PowerExtension.realWithHeads E).pow v (m)) * v * (((a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n)))) ^ J)⁻¹ * (((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (p)) * ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (p)))) := by
    filter_upwards [hF] with v ⟨⟨hm, hn, hp⟩, _, hp2⟩
    rcases hk with hk | ⟨-, hd, hk⟩
    · have v0 := pos_of_irrational E (c := 2) hk (by simpa using hJ) hm hn
      have w1 := base_pos_of_irrational E hk hp
      obtain ⟨g1, g2⟩ := root_powers_real hJ k0 w1
      have w2 := base_pos_of_irrational E hk hp2
      obtain ⟨h1, h2⟩ := root_powers_real hJ k0 w2
      have r1 := Real.rpow_pos_of_pos w1 (1 * κ⁻¹)
      have r2 := Real.rpow_pos_of_pos w2 (1 * κ⁻¹)
      refine ⟨v0.ne', w1.ne', w2.ne', .inl v0, .inl w1, .inl w2, quotient_powers_real E rfl N0 k0 v0 (mul_pos r1 r2) ?_ ?_⟩
      · exact (Real.mul_rpow r1.le r2.le).trans (congrArg₂ _ g1 h1)
      · refine (Real.mul_rpow r1.le r2.le).trans ((congrArg₂ _ g2 h2).trans ?_)
        rw [mul_zpow, mul_inv]
        exact mul_mul_mul_comm _ _ _ _
    · obtain ⟨q, rfl⟩ := (hD _).2.1 hd
      have hk : κ = (q.den : ℝ) := by
        refine hk.trans ((hD _).1.trans ?_); simp [Heads.ratValue?_cast]
      subst hk
      simp only [one_mul]
      obtain ⟨r1, r2, r3⟩ := L.root_over_denominator J hp
      obtain ⟨q1, q2, q3⟩ := L.root_over_denominator J hp2
      refine ⟨L.pow.ne_zero _ _ hm, L.pow.ne_zero _ _ hp, L.pow.ne_zero _ _ hp2, (L.power_over_denominator hJ N0 hm (hsq v hn).1).1, r1, q1,
        L.quotient_powers hJ N0 hm (hsq v hn).1 (mul_ne_zero (L.alg.ne_zero _ _ r1) (L.alg.ne_zero _ _ q1)) ?_ ?_⟩
      · rw [mul_zpow, r2, q2]
      · rw [mul_zpow, r3, q3, mul_zpow, mul_inv]
        exact mul_mul_mul_comm _ _ _ _
  have pa : (PowerExtension.realWithHeads E).powDefined (a1 * a2) (p + (m + 1) * (2 * n)⁻¹) ∧ (PowerExtension.realWithHeads E).pow (a1 * a2) (p + (m + 1) * (2 * n)⁻¹) = (a1 * a2) ^ J := by
    rw [hJ]; exact ⟨L.pow.int_defined _ _ a0, L.pow.pow_int _ _⟩
  have p1 : ∀ u, u ≠ 0 → (PowerExtension.realWithHeads E).powDefined u (p + (m + 1) * (2 * n)⁻¹ + 1) ∧ (PowerExtension.realWithHeads E).pow u (p + (m + 1) * (2 * n)⁻¹ + 1) = u ^ (J + 1) := fun u hu => by
    rw [hJ, show (J : ℝ) + 1 = ((J + 1 : ℤ) : ℝ) by push_cast; rfl]
    exact ⟨L.pow.int_defined _ _ hu, L.pow.pow_int _ _⟩
  refine ⟨κ * (a1 * a2) ^ J * (2 * n)⁻¹, fun v => (((PowerExtension.realWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) * (2 * n * (a1 * a2) * (κ * v * ((a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n)))))⁻¹), ?_⟩
  filter_upwards [hF, key] with v ⟨⟨hm, hn, hp⟩, _, hp2⟩ ⟨v0, w1, w2, d1, d2, d2b, d3, e3, d4, e4⟩
  have hW1 : HasStrictDerivAt (fun w => a1 + b1 * (PowerExtension.realWithHeads E).pow w n) (b1 * (n * ((PowerExtension.realWithHeads E).pow v (n)) / v)) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b1).const_add a1).congr_deriv (by simp only [id]; ring)
  have hW2 : HasStrictDerivAt (fun w => a2 + b2 * (PowerExtension.realWithHeads E).pow w n) (b2 * (n * ((PowerExtension.realWithHeads E).pow v (n)) / v)) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b2).const_add a2).congr_deriv (by simp only [id]; ring)
  have g1 := L.alg.ne_zero _ _ d2
  have g2 := L.alg.ne_zero _ _ d2b
  have g0 := mul_ne_zero g1 g2
  have W0 := mul_ne_zero w1 w2
  have eW : ((a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n)))) = (a1 * a2) + (b1 * b2) * ((PowerExtension.realWithHeads E).pow v (2 * n)) := by rw [(hsq v hn).2]; linear_combination ((PowerExtension.realWithHeads E).pow v (n)) * hab
  have dy := L.quotient_deriv (A := (a1 * a2)) (B := (b1 * b2)) (X := ((PowerExtension.realWithHeads E).pow v (2 * n))) (W := ((a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))))) (k := κ) (N := 2 * n) (g := fun w => (PowerExtension.realWithHeads E).pow (a1 + b1 * (PowerExtension.realWithHeads E).pow w n) (1 * κ⁻¹) * (PowerExtension.realWithHeads E).pow (a2 + b2 * (PowerExtension.realWithHeads E).pow w n) (1 * κ⁻¹)) d1
    (((hasStrictDerivAt_powerExtension_comp L.pow hW1 d2).fun_mul (hasStrictDerivAt_powerExtension_comp L.pow hW2 d2b)).congr_deriv (by
      rw [(hsq v hn).2]
      generalize ((PowerExtension.realWithHeads E).pow (a1 + b1 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) = r1
      generalize ((PowerExtension.realWithHeads E).pow (a2 + b2 * ((PowerExtension.realWithHeads E).pow v (n))) (1 * κ⁻¹)) = r2
      generalize ((PowerExtension.realWithHeads E).pow v (n)) = x at *
      have hs : b1 * (a2 + b2 * x) + b2 * (a1 + b1 * x) = 2 * (b1 * b2) * x := by linear_combination hab
      clear * - hs w1 w2 v0 k0
      generalize a1 + b1 * x = u1 at *
      generalize a2 + b2 * x = u2 at *
      field_simp
      linear_combination r1 * r2 * n * x * hs)) g0 k0 eW W0
  obtain ⟨z0, e5⟩ := quotient_integrand (J := J) a0 N0 k0 v0 W0 eW e4
  have z0' := z0
  rw [show -1 * (b1 * b2) = -1 * b1 * b2 by ring] at z0' e5
  have yp := mul_ne_zero (mul_ne_zero (L.alg.ne_zero _ _ d1) (inv_ne_zero g0)) (mul_ne_zero (mul_ne_zero N0 a0) (inv_ne_zero (mul_ne_zero (mul_ne_zero k0 v0) W0)))
  refine ⟨⟨?_, dy, yp⟩, ⟨?_, by rw [pa.2]⟩, ?_, ?_⟩
  · simp only [kd, k0, hn, d1, d2, d2b, g0, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, N0, pa.1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, N0, d3, d4, e3, z0', (p1 _ z0').1, L.alg.ne_zero _ _ (p1 _ z0').1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · rw [e3, (p1 _ z0').2]
    rw [mul_assoc] ; exact e5


/-- The power-coordinate substitution with `k(p)` equal to the denominator of rational `p`. -/
def rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent : CalculusRule := { rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution with
  id := "integration.rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent"
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.fn "k" (.args [(.var "p")])) (.int 0),
    .eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  description := "Rubi 1.1.3.2 #95 with the rational exponent denominator" }

/-- The same registered heads as the original rule. -/
noncomputable def rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent.heads : List HeadSemantics := rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution.heads

/-- Instance: `a = b = n = 1`, `m = p = -1/2`, and `k(-1/2) = 2`, near `x = 1/2`. -/
theorem rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent.heads rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent.heads, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution.heads, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  have hD := hE Heads.denominator (by simp [rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent.heads, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution.heads]) _ rfl
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionWithRationalExponent, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨⟨N0, J, hJ⟩, -, -, ⟨kd, k0⟩, hk, -, a0, -, -, -⟩ := hc
  generalize hκ : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = κ at *
  have n0 := N0
  have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) ≠ 0 ∧ (PowerExtension.complexWithHeads E).powDefined v (n * κ⁻¹) ∧ (PowerExtension.complexWithHeads E).powDefined (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹) ∧
      ((PowerExtension.complexWithHeads E).powDefined (((PowerExtension.complexWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ) ∧ ((PowerExtension.complexWithHeads E).pow (((PowerExtension.complexWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ)) = ((PowerExtension.complexWithHeads E).pow v (n)) * (a + b * ((PowerExtension.complexWithHeads E).pow v (n)))⁻¹ ∧ (PowerExtension.complexWithHeads E).powDefined (((PowerExtension.complexWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ * ((m + 1) * n⁻¹) + -1 * 1) ∧
        ((PowerExtension.complexWithHeads E).pow (((PowerExtension.complexWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) (κ * ((m + 1) * n⁻¹) + -1 * 1)) * (((PowerExtension.complexWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) = ((PowerExtension.complexWithHeads E).pow v (m)) * v * ((a + b * ((PowerExtension.complexWithHeads E).pow v (n))) ^ J)⁻¹ * ((PowerExtension.complexWithHeads E).pow (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (p))) := by
    filter_upwards [hF] with v ⟨hm, hn, hp⟩
    obtain ⟨q, rfl⟩ := (hD _).2.1 hk.2.1
    have hk : κ = (q.den : ℂ) := by
      refine hk.2.2.trans ((hD _).1.trans ?_); simp [Heads.ratValue?_cast]
    subst hk
    simp only [one_mul]
    obtain ⟨r1, r2, r3⟩ := L.root_over_denominator J hp
    exact ⟨L.pow.ne_zero _ _ hm, L.pow.ne_zero _ _ hp, (L.power_over_denominator hJ N0 hm hn).1, r1, L.quotient_powers hJ N0 hm hn (L.alg.ne_zero _ _ r1) r2 r3⟩
  have pa : (PowerExtension.complexWithHeads E).powDefined a (p + (m + 1) * n⁻¹) ∧ (PowerExtension.complexWithHeads E).pow a (p + (m + 1) * n⁻¹) = a ^ J := by
    rw [hJ]; exact ⟨L.pow.int_defined _ _ a0, L.pow.pow_int _ _⟩
  have p1 : ∀ u, u ≠ 0 → (PowerExtension.complexWithHeads E).powDefined u (p + (m + 1) * n⁻¹ + 1) ∧ (PowerExtension.complexWithHeads E).pow u (p + (m + 1) * n⁻¹ + 1) = u ^ (J + 1) := fun u hu => by
    rw [hJ, show (J : ℂ) + 1 = ((J + 1 : ℤ) : ℂ) by push_cast; rfl]
    exact ⟨L.pow.int_defined _ _ hu, L.pow.pow_int _ _⟩
  refine ⟨κ * a ^ J * (n)⁻¹, fun v => (((PowerExtension.complexWithHeads E).pow v (n * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a + b * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹))⁻¹) * (n * a * (κ * v * (a + b * ((PowerExtension.complexWithHeads E).pow v (n))))⁻¹), ?_⟩
  filter_upwards [hF, key] with v ⟨hm, hn, hp⟩ ⟨v0, w1, d1, d2, d3, e3, d4, e4⟩
  have hW1 : HasStrictDerivAt (fun w => a + b * (PowerExtension.complexWithHeads E).pow w n) (b * (n * ((PowerExtension.complexWithHeads E).pow v (n)) / v)) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b).const_add a).congr_deriv (by simp only [id]; ring)
  have g0 := L.alg.ne_zero _ _ d2
  have W0 := w1
  have dy := L.quotient_deriv (A := a) (B := b) (X := ((PowerExtension.complexWithHeads E).pow v (n))) (W := (a + b * ((PowerExtension.complexWithHeads E).pow v (n)))) (k := κ) (N := n) (g := fun w => (PowerExtension.complexWithHeads E).pow (a + b * (PowerExtension.complexWithHeads E).pow w n) (1 * κ⁻¹)) d1
    ((hasStrictDerivAt_powerExtension_comp L.pow hW1 d2).congr_deriv (by field_simp)) g0 k0 rfl W0
  obtain ⟨z0, e5⟩ := quotient_integrand (J := J) a0 N0 k0 v0 W0 rfl e4
  have yp := mul_ne_zero (mul_ne_zero (L.alg.ne_zero _ _ d1) (inv_ne_zero g0)) (mul_ne_zero (mul_ne_zero N0 a0) (inv_ne_zero (mul_ne_zero (mul_ne_zero k0 v0) W0)))
  refine ⟨⟨?_, dy, yp⟩, ⟨?_, by rw [pa.2]⟩, ?_, ?_⟩
  · simp only [kd, k0, hn, d1, d2, g0, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, pa.1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, d3, d4, e3, z0, (p1 _ z0).1, L.alg.ne_zero _ _ (p1 _ z0).1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · rw [e3, (p1 _ z0).2]
    exact e5

/-- The power-coordinate substitution with `k(p)` equal to the denominator of rational `p`. -/
def rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent : CalculusRule := { rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution with
  id := "integration.rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.fn "k" (.args [(.var "p")])) (.int 0),
    .eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  description := "Rubi 1.1.3.2 #96 with the rational exponent denominator" }

/-- The same registered heads as the original rule. -/
noncomputable def rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent.heads : List HeadSemantics := rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution.heads

/-- Instance: `a1 = a2 = b1 = 1`, `b2 = -1`, `m = 1`, `n = 2`, `p = -1/2`, and
`k(-1/2) = 2`, near `x = 1/2`. -/
theorem rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent.heads rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent.heads, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution.heads, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  have hD := hE Heads.denominator (by simp [rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent.heads, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionWithRationalExponent, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hab, ⟨N0, J, hJ⟩, -, -, ⟨kd, k0⟩, hk, -, a1n, -, -, -, a2n, -⟩ := hc
  generalize hκ : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = κ at *
  have n0 : n ≠ 0 := right_ne_zero_of_mul N0
  have a0 := mul_ne_zero a1n a2n
  have hsq : ∀ v, (PowerExtension.complexWithHeads E).powDefined v (n) → (PowerExtension.complexWithHeads E).powDefined v (2 * n) ∧ ((PowerExtension.complexWithHeads E).pow v (2 * n)) = ((PowerExtension.complexWithHeads E).pow v (n)) ^ 2 := fun v h => by
    have := L.alg.mul_int v n 2 h
    rw [mul_comm 2 n]
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) ≠ 0 ∧ (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) ≠ 0 ∧ (PowerExtension.complexWithHeads E).powDefined v (2 * n * κ⁻¹) ∧ (PowerExtension.complexWithHeads E).powDefined (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹) ∧ (PowerExtension.complexWithHeads E).powDefined (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹) ∧
      ((PowerExtension.complexWithHeads E).powDefined (((PowerExtension.complexWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ) ∧ ((PowerExtension.complexWithHeads E).pow (((PowerExtension.complexWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ)) = ((PowerExtension.complexWithHeads E).pow v (2 * n)) * ((a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))))⁻¹ ∧ (PowerExtension.complexWithHeads E).powDefined (((PowerExtension.complexWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ * ((m + 1) * (2 * n)⁻¹) + -1 * 1) ∧
        ((PowerExtension.complexWithHeads E).pow (((PowerExtension.complexWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) (κ * ((m + 1) * (2 * n)⁻¹) + -1 * 1)) * (((PowerExtension.complexWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) = ((PowerExtension.complexWithHeads E).pow v (m)) * v * (((a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n)))) ^ J)⁻¹ * (((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (p)) * ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (p)))) := by
    filter_upwards [hF] with v ⟨⟨hm, hn, hp⟩, _, hp2⟩
    obtain ⟨q, rfl⟩ := (hD _).2.1 hk.2.1
    have hk : κ = (q.den : ℂ) := by
      refine hk.2.2.trans ((hD _).1.trans ?_); simp [Heads.ratValue?_cast]
    subst hk
    simp only [one_mul]
    obtain ⟨r1, r2, r3⟩ := L.root_over_denominator J hp
    obtain ⟨q1, q2, q3⟩ := L.root_over_denominator J hp2
    refine ⟨L.pow.ne_zero _ _ hm, L.pow.ne_zero _ _ hp, L.pow.ne_zero _ _ hp2, (L.power_over_denominator hJ N0 hm (hsq v hn).1).1, r1, q1,
      L.quotient_powers hJ N0 hm (hsq v hn).1 (mul_ne_zero (L.alg.ne_zero _ _ r1) (L.alg.ne_zero _ _ q1)) ?_ ?_⟩
    · rw [mul_zpow, r2, q2]
    · rw [mul_zpow, r3, q3, mul_zpow, mul_inv]
      exact mul_mul_mul_comm _ _ _ _
  have pa : (PowerExtension.complexWithHeads E).powDefined (a1 * a2) (p + (m + 1) * (2 * n)⁻¹) ∧ (PowerExtension.complexWithHeads E).pow (a1 * a2) (p + (m + 1) * (2 * n)⁻¹) = (a1 * a2) ^ J := by
    rw [hJ]; exact ⟨L.pow.int_defined _ _ a0, L.pow.pow_int _ _⟩
  have p1 : ∀ u, u ≠ 0 → (PowerExtension.complexWithHeads E).powDefined u (p + (m + 1) * (2 * n)⁻¹ + 1) ∧ (PowerExtension.complexWithHeads E).pow u (p + (m + 1) * (2 * n)⁻¹ + 1) = u ^ (J + 1) := fun u hu => by
    rw [hJ, show (J : ℂ) + 1 = ((J + 1 : ℤ) : ℂ) by push_cast; rfl]
    exact ⟨L.pow.int_defined _ _ hu, L.pow.pow_int _ _⟩
  refine ⟨κ * (a1 * a2) ^ J * (2 * n)⁻¹, fun v => (((PowerExtension.complexWithHeads E).pow v (2 * n * κ⁻¹)) * (((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) * ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)))⁻¹) * (2 * n * (a1 * a2) * (κ * v * ((a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n)))))⁻¹), ?_⟩
  filter_upwards [hF, key] with v ⟨⟨hm, hn, hp⟩, _, hp2⟩ ⟨v0, w1, w2, d1, d2, d2b, d3, e3, d4, e4⟩
  have hW1 : HasStrictDerivAt (fun w => a1 + b1 * (PowerExtension.complexWithHeads E).pow w n) (b1 * (n * ((PowerExtension.complexWithHeads E).pow v (n)) / v)) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b1).const_add a1).congr_deriv (by simp only [id]; ring)
  have hW2 : HasStrictDerivAt (fun w => a2 + b2 * (PowerExtension.complexWithHeads E).pow w n) (b2 * (n * ((PowerExtension.complexWithHeads E).pow v (n)) / v)) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b2).const_add a2).congr_deriv (by simp only [id]; ring)
  have g1 := L.alg.ne_zero _ _ d2
  have g2 := L.alg.ne_zero _ _ d2b
  have g0 := mul_ne_zero g1 g2
  have W0 := mul_ne_zero w1 w2
  have eW : ((a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n)))) = (a1 * a2) + (b1 * b2) * ((PowerExtension.complexWithHeads E).pow v (2 * n)) := by rw [(hsq v hn).2]; linear_combination ((PowerExtension.complexWithHeads E).pow v (n)) * hab
  have dy := L.quotient_deriv (A := (a1 * a2)) (B := (b1 * b2)) (X := ((PowerExtension.complexWithHeads E).pow v (2 * n))) (W := ((a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) * (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))))) (k := κ) (N := 2 * n) (g := fun w => (PowerExtension.complexWithHeads E).pow (a1 + b1 * (PowerExtension.complexWithHeads E).pow w n) (1 * κ⁻¹) * (PowerExtension.complexWithHeads E).pow (a2 + b2 * (PowerExtension.complexWithHeads E).pow w n) (1 * κ⁻¹)) d1
    (((hasStrictDerivAt_powerExtension_comp L.pow hW1 d2).fun_mul (hasStrictDerivAt_powerExtension_comp L.pow hW2 d2b)).congr_deriv (by
      rw [(hsq v hn).2]
      generalize ((PowerExtension.complexWithHeads E).pow (a1 + b1 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) = r1
      generalize ((PowerExtension.complexWithHeads E).pow (a2 + b2 * ((PowerExtension.complexWithHeads E).pow v (n))) (1 * κ⁻¹)) = r2
      generalize ((PowerExtension.complexWithHeads E).pow v (n)) = x at *
      have hs : b1 * (a2 + b2 * x) + b2 * (a1 + b1 * x) = 2 * (b1 * b2) * x := by linear_combination hab
      clear * - hs w1 w2 v0 k0
      generalize a1 + b1 * x = u1 at *
      generalize a2 + b2 * x = u2 at *
      field_simp
      linear_combination r1 * r2 * n * x * hs)) g0 k0 eW W0
  obtain ⟨z0, e5⟩ := quotient_integrand (J := J) a0 N0 k0 v0 W0 eW e4
  have z0' := z0
  rw [show -1 * (b1 * b2) = -1 * b1 * b2 by ring] at z0' e5
  have yp := mul_ne_zero (mul_ne_zero (L.alg.ne_zero _ _ d1) (inv_ne_zero g0)) (mul_ne_zero (mul_ne_zero N0 a0) (inv_ne_zero (mul_ne_zero (mul_ne_zero k0 v0) W0)))
  refine ⟨⟨?_, dy, yp⟩, ⟨?_, by rw [pa.2]⟩, ?_, ?_⟩
  · simp only [kd, k0, hn, d1, d2, d2b, g0, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, N0, pa.1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · simp only [kd, n0, N0, d3, d4, e3, z0', (p1 _ z0').1, L.alg.ne_zero _ _ (p1 _ z0').1, ne_eq, not_false_eq_true, and_self, and_true, true_and, or_true]
  · rw [e3, (p1 _ z0').2]
    rw [mul_assoc] ; exact e5


/-- Integrate in the logarithmic coordinate before exponentiating; this keeps the branch information
lost by taking a principal power of the exponentiated coordinate. -/
def rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate : CalculusRule := { rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution with
  id := "integration.rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate"
  result := .app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.pow (.var "n") (.int (-1)))) (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "x"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .exp (.var "x")))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "n") (.app1 .ln (.var "x"))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))))]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .nrat (.var "p"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  description := "Rubi 1.1.3.2 #95 with a logarithmic coordinate for irrational p" }

/-- The logarithmic coordinate uses no registered heads. -/
def rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate.heads : List HeadSemantics := []

private theorem slit_of_irrational_coordinate (E : HeadInterpretation ℂ) {x m n p : ℂ} {c : ℚ} {J : ℤ}
    (hp : ¬∃ q : ℚ, p = q) (h : p + (m + 1) * (c * n)⁻¹ = J)
    (hm : (PowerExtension.complexWithHeads E).powDefined x m)
    (hn : (PowerExtension.complexWithHeads E).powDefined x n) : x ∈ Complex.slitPlane := by
  rcases hm with hm | ⟨-, i, hi⟩
  · exact hm
  rcases hn with hn | ⟨-, j, hj⟩
  · exact hn
  refine absurd ⟨J - (i + 1) * (c * j)⁻¹, ?_⟩ hp
  push_cast
  rw [← hi, ← hj, ← h]
  ring

private theorem slit_of_irrational_power (E : HeadInterpretation ℂ) {x p : ℂ} (hp : ¬∃ q : ℚ, p = q)
    (h : (PowerExtension.complexWithHeads E).powDefined x p) : x ∈ Complex.slitPlane := by
  rcases h with h | ⟨-, i, hi⟩
  · exact h
  · exact absurd ⟨i, by push_cast; exact hi⟩ hp

/-- Instance: `a = b = n = 1`, `p = -1/√2`, `m = -1-p`, at `x = 1/2`. -/
theorem rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate.heads rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitutionLogCoordinate, rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨⟨n0, J, hJ⟩, -, -, hp, -, a0, -, -, -⟩ := hc
  let P := PowerExtension.complexWithHeads E
  let W := fun v => a + b * P.pow v n
  let s := (m + 1) * n⁻¹
  let y := fun v => n * Complex.log v + -1 * Complex.log (W v)
  refine ⟨a ^ J * n⁻¹, fun v => n * a * (v * W v)⁻¹, ?_⟩
  filter_upwards [hF] with v ⟨hm, hn, hpw⟩
  have hx := slit_of_irrational_coordinate E (c := 1) hp (by simpa using hJ) hm hn
  have hw := slit_of_irrational_power E hp hpw
  have v0 := Complex.slitPlane_ne_zero hx
  have w0 := Complex.slitPlane_ne_zero hw
  have dW : HasStrictDerivAt W (b * (n * (P.pow v n / v))) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b).const_add a).congr_deriv (by simp only [P, div_eq_mul_inv, id]; ring)
  have dy : HasStrictDerivAt y (n * a * (v * W v)⁻¹) v := by
    refine (((Complex.hasStrictDerivAt_log hx).const_mul n).add (((Complex.hasStrictDerivAt_log hw).comp v dW).const_mul (-1))).congr_deriv ?_
    change _ = n * a * (v * W v)⁻¹
    change W v ≠ 0 at w0
    dsimp only [W] at w0 ⊢
    generalize P.pow v n = X at *
    field_simp
    ring
  have he : Complex.exp (y v) = P.pow v n * (W v)⁻¹ := by
    change Complex.exp (n * Complex.log v + -1 * Complex.log (W v)) = v ^ n * (W v)⁻¹
    rw [Complex.exp_add, neg_one_mul, Complex.exp_neg, Complex.exp_log w0, Complex.cpow_def_of_ne_zero v0, mul_comm n]
  have ht : Complex.exp (s * y v) = P.pow v m * v * ((W v) ^ J)⁻¹ * P.pow (W v) p := by
    have h1 : s * n = m + 1 := by dsimp [s]; field_simp
    have h2 : s = (J : ℂ) - p := by dsimp [s]; linear_combination hJ
    have h3 : s * y v = Complex.log v * m + Complex.log v - Complex.log (W v) * J + Complex.log (W v) * p := by
      calc
        _ = Complex.log v * (s * n) - Complex.log (W v) * s := by dsimp [y]; ring
        _ = _ := by rw [h1, h2]; ring
    change Complex.exp (s * y v) = v ^ m * v * ((W v) ^ J)⁻¹ * (W v) ^ p
    rw [h3, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_log v0,
      ← Complex.cpow_def_of_ne_zero v0, ← Complex.cpow_def_of_ne_zero w0, Complex.cpow_intCast,
      ← Complex.cpow_def_of_ne_zero w0, div_eq_mul_inv]
  obtain ⟨z0, eq⟩ := quotient_integrand (J := J) (k := (1 : ℂ)) (Y := (1 : ℂ)) a0 n0 one_ne_zero v0 w0 (rfl : W v = a + b * P.pow v n) (by simpa only [mul_one] using ht)
  have hz0 : 1 + -1 * b * Complex.exp (y v) ≠ 0 := by rwa [he]
  have dJ : P.powDefined a (p + s) := by rw [show p + s = J from hJ]; exact L.pow.int_defined _ _ a0
  have eJ : P.pow a (p + s) = a ^ J := by rw [show p + s = J from hJ]; exact L.pow.pow_int _ _
  have hJ1 : p + s + 1 = ((J + 1 : ℤ) : ℂ) := by push_cast; rw [show p + s = J from hJ]
  have dZ : P.powDefined (1 + -1 * b * Complex.exp (y v)) (p + s + 1) := by rw [hJ1]; exact L.pow.int_defined _ _ hz0
  have eZ : P.pow (1 + -1 * b * Complex.exp (y v)) (p + s + 1) = (1 + -1 * b * Complex.exp (y v)) ^ (J + 1) := by
    rw [hJ1]; exact L.pow.pow_int _ _
  have hxd : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined v := v0
  have hwd : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (W v) := w0
  have pZ := L.alg.ne_zero _ _ dZ
  refine ⟨⟨⟨hxd, hn, hwd⟩, dy, mul_ne_zero (mul_ne_zero n0 a0) (inv_ne_zero (mul_ne_zero v0 w0))⟩,
    ⟨⟨⟨n0, .inr dJ⟩, n0⟩, by rw [eJ]⟩,
    ⟨n0, ⟨n0, .inr dZ⟩, pZ⟩, ?_⟩
  change P.pow v m * P.pow (W v) p = a ^ J * n⁻¹ *
    (Complex.exp (s * y v) * (P.pow (1 + -1 * b * Complex.exp (y v)) (p + s + 1))⁻¹ * (n * a * (v * W v)⁻¹))
  rw [eZ, he]
  simpa only [one_mul, mul_one] using eq


/-- The logarithmic coordinate for two binomial factors. The two logarithms are kept separate,
so the product of their arguments need not avoid the principal cut. -/
def rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate : CalculusRule := { rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution with
  id := "integration.rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate"
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a1") (.var "a2")) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "x"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.app1 .exp (.var "x")))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app1 .ln (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.app1 .ln (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n"))))) (.app1 .ln (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .nrat (.var "p"),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  description := "Rubi 1.1.3.2 #96 with a logarithmic coordinate for irrational p" }

/-- The logarithmic coordinate uses no registered heads. -/
def rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate.heads : List HeadSemantics := []

/-- Instance: `a1 = a2 = b1 = n = 1`, `b2 = -1`, `p = -1/√2`, `m = -1-2*p`, at `x = 1/2`. -/
theorem rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate.heads rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitutionLogCoordinate, rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2,
    env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hab, ⟨N0, J, hJ⟩, -, -, hp, -, a10, -, _, -, a20, -⟩ := hc
  let P := PowerExtension.complexWithHeads E
  let W1 := fun v => a1 + b1 * P.pow v n
  let W2 := fun v => a2 + b2 * P.pow v n
  let W := fun v => W1 v * W2 v
  let A := a1 * a2
  let B := b1 * b2
  let N := 2 * n
  let s := (m + 1) * N⁻¹
  let y := fun v => N * Complex.log v + -1 * (Complex.log (W1 v) + Complex.log (W2 v))
  have A0 : A ≠ 0 := mul_ne_zero a10 a20
  refine ⟨A ^ J * N⁻¹, fun v => N * A * (v * W v)⁻¹, ?_⟩
  filter_upwards [hF] with v ⟨⟨hm, hn, hp1⟩, _, hp2⟩
  have hx := slit_of_irrational_coordinate E (c := 2) hp (by simpa using hJ) hm hn
  have hw1 := slit_of_irrational_power E hp hp1
  have hw2 := slit_of_irrational_power E hp hp2
  have v0 := Complex.slitPlane_ne_zero hx
  have w10 : W1 v ≠ 0 := Complex.slitPlane_ne_zero hw1
  have w20 : W2 v ≠ 0 := Complex.slitPlane_ne_zero hw2
  have w0 : W v ≠ 0 := mul_ne_zero w10 w20
  have hsq : P.pow v N = (P.pow v n) ^ 2 := by
    rw [show N = n * ((2 : ℤ) : ℂ) by push_cast; dsimp [N]; ring]
    exact (L.alg.mul_int _ _ _ hn).2
  have eW : W v = A + B * P.pow v N := by
    rw [hsq]
    dsimp [W, W1, W2, A, B]
    linear_combination P.pow v n * hab
  have dW1 : HasStrictDerivAt W1 (b1 * (n * (P.pow v n / v))) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b1).const_add a1).congr_deriv (by simp only [P, div_eq_mul_inv, id]; ring)
  have dW2 : HasStrictDerivAt W2 (b2 * (n * (P.pow v n / v))) v :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) hn).const_mul b2).const_add a2).congr_deriv (by simp only [P, div_eq_mul_inv, id]; ring)
  have dy : HasStrictDerivAt y (N * A * (v * W v)⁻¹) v := by
    have d1 := (Complex.hasStrictDerivAt_log (show W1 v ∈ Complex.slitPlane from hw1)).comp v dW1
    have d2 := (Complex.hasStrictDerivAt_log (show W2 v ∈ Complex.slitPlane from hw2)).comp v dW2
    refine (((Complex.hasStrictDerivAt_log hx).const_mul N).add ((d1.add d2).const_mul (-1))).congr_deriv ?_
    dsimp only [W, W1, W2, A, N] at w10 w20 ⊢
    generalize P.pow v n = X at *
    field_simp [v0, w10, w20]
    ring_nf
    have ww : X * b2 + a2 ≠ 0 := by simpa only [mul_comm X, add_comm (b2 * X)] using w20
    field_simp [ww]
    ring_nf
    linear_combination X * hab
  have he : Complex.exp (y v) = P.pow v N * (W v)⁻¹ := by
    change Complex.exp (N * Complex.log v + -1 * (Complex.log (W1 v) + Complex.log (W2 v))) = v ^ N * (W1 v * W2 v)⁻¹
    rw [Complex.exp_add, neg_one_mul, Complex.exp_neg, Complex.exp_add, Complex.exp_log w10, Complex.exp_log w20,
      Complex.cpow_def_of_ne_zero v0, mul_comm N]
  have ht : Complex.exp (s * y v) = P.pow v m * v * ((W v) ^ J)⁻¹ * (P.pow (W1 v) p * P.pow (W2 v) p) := by
    have h1 : s * N = m + 1 := by dsimp [s]; field_simp [show N ≠ 0 from N0]
    have h2 : s = (J : ℂ) - p := by dsimp [s, N]; linear_combination hJ
    have h3 : s * y v = (Complex.log v * m + Complex.log v) - Complex.log (W1 v) * J -
        Complex.log (W2 v) * J + Complex.log (W1 v) * p + Complex.log (W2 v) * p := by
      calc
        _ = Complex.log v * (s * N) - (Complex.log (W1 v) + Complex.log (W2 v)) * s := by dsimp [y]; ring
        _ = _ := by rw [h1, h2]; ring
    change Complex.exp (s * y v) = v ^ m * v * ((W1 v * W2 v) ^ J)⁻¹ * ((W1 v) ^ p * (W2 v) ^ p)
    rw [h3, Complex.exp_add, Complex.exp_add, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_log v0,
      ← Complex.cpow_def_of_ne_zero v0, ← Complex.cpow_def_of_ne_zero w10, ← Complex.cpow_def_of_ne_zero w20,
      ← Complex.cpow_def_of_ne_zero w10, ← Complex.cpow_def_of_ne_zero w20, Complex.cpow_intCast, Complex.cpow_intCast,
      mul_zpow, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  obtain ⟨z0, eq⟩ := quotient_integrand (J := J) (k := (1 : ℂ)) (Y := (1 : ℂ)) A0 N0 one_ne_zero v0 w0 eW (by simpa only [mul_one] using ht)
  rw [show -1 * B = -1 * b1 * b2 by dsimp [B]; ring] at z0 eq
  have hz0 : 1 + -1 * b1 * b2 * Complex.exp (y v) ≠ 0 := by rwa [he]
  have dJ : P.powDefined A (p + s) := by rw [show p + s = J from hJ]; exact L.pow.int_defined _ _ A0
  have eJ : P.pow A (p + s) = A ^ J := by rw [show p + s = J from hJ]; exact L.pow.pow_int _ _
  have hJ1 : p + s + 1 = ((J + 1 : ℤ) : ℂ) := by push_cast; rw [show p + s = J from hJ]
  have dZ : P.powDefined (1 + -1 * b1 * b2 * Complex.exp (y v)) (p + s + 1) := by rw [hJ1]; exact L.pow.int_defined _ _ hz0
  have eZ : P.pow (1 + -1 * b1 * b2 * Complex.exp (y v)) (p + s + 1) = (1 + -1 * b1 * b2 * Complex.exp (y v)) ^ (J + 1) := by
    rw [hJ1]; exact L.pow.pow_int _ _
  have hxd : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined v := v0
  have hw1d : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (W1 v) := w10
  have hw2d : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (W2 v) := w20
  have pZ := L.alg.ne_zero _ _ dZ
  refine ⟨⟨⟨hxd, ⟨⟨hn, hw1d⟩, hn, hw2d⟩⟩, dy, mul_ne_zero (mul_ne_zero N0 A0) (inv_ne_zero (mul_ne_zero v0 w0))⟩,
    ⟨⟨⟨N0, .inr dJ⟩, N0⟩, by rw [eJ]⟩,
    ⟨N0, ⟨N0, .inr dZ⟩, pZ⟩, ?_⟩
  change (P.pow v m * P.pow (W1 v) p) * P.pow (W2 v) p = A ^ J * N⁻¹ *
    (Complex.exp (s * y v) * (P.pow (1 + -1 * b1 * b2 * Complex.exp (y v)) (p + s + 1))⁻¹ * (N * A * (v * W v)⁻¹))
  rw [eZ, he, mul_assoc (P.pow v m)]
  simpa only [one_mul, mul_one] using eq

end

end OSR.Rubi

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_scaled_binomial_log {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {log : 𝕜 → 𝕜} {a b k m n t : 𝕜} (hb : b ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (hm : m = n - 1) (ht : P.powDefined t n)
    (hl : HasDerivAt log (k * (a + b * P.pow t n))⁻¹ (k * (a + b * P.pow t n))) :
    HasDerivAt (fun w => log (k * (a + b * P.pow w n)) * (b * n)⁻¹)
      (P.pow t m * (a + b * P.pow t n)⁻¹) t := by
  have hN := K.deriv t n ht
  rw [← hm] at hN
  have hY : HasDerivAt (fun w => k * (a + b * P.pow w n)) (k * (b * n) * P.pow t m) t := by
    simpa only [mul_assoc] using ((hN.const_mul b).const_add a).const_mul k
  exact ((hl.comp t hY).mul_const (b * n)⁻¹).congr_deriv (by
    rw [mul_inv]
    calc
      _ = P.pow t m * (a + b * P.pow t n)⁻¹ * ((k⁻¹ * k) * ((b * n) * (b * n)⁻¹)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hk, mul_inv_cancel₀ (mul_ne_zero hb hn), mul_one, mul_one])

/-- Over the reals, write the logarithm of the absolute value. -/
def rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_03_02Rule002XPowerOverBinomialClosedForm with
  id := "integration.rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm"
  result := .app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))
  description := "A power over a binomial, with the real logarithm of an absolute value" }

def rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -2`, `b = k(a,b,n) = 1`, `n = 2`, `m = 1`, near `x = 1`. -/
theorem rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm.heads rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm.body rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm.result
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAbsoluteValueForm, rubi01_01_03_02Rule002XPowerOverBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, ln_defined_abs_real, ln_abs_real] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, b, n] = k at *
  obtain ⟨hm, ⟨kd, k0⟩, -, -, b0, n0⟩ := hc
  have h0 : ∀ᶠ w in 𝓝 t, a + b * (PowerExtension.realWithHeads E).pow w n ≠ 0 := hF.2.2.mono fun w hw =>
    hw.elim id fun hd => (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hd
  refine ⟨⟨⟨⟨⟨kd, hF.2.1⟩, .of_forall fun w => abs_defined_real E _⟩, k0, h0⟩, .inl ⟨b0, n0⟩⟩, ?_⟩
  simpa only [mul_inv, mul_comm b⁻¹ n⁻¹] using hasDerivAt_scaled_binomial_log (InterpretationLaws.realWithHeads E).pow
    b0 n0 k0 (by simpa only [sub_eq_add_neg] using hm) hF.2.1.self_of_nhds
    (Real.hasDerivAt_log (mul_ne_zero k0 h0.self_of_nhds))

/-- Keep the complex result unchanged, removing only the principal logarithm's cut. -/
def rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule002XPowerOverBinomialClosedForm with
  id := "integration.rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))]
  description := "A power over a binomial, off the principal logarithm's cut" }

def rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.conditions rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.body rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp only [rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts] at hc
  slope_values [rubi01_01_03_02Rule002XPowerOverBinomialClosedForm] at hc
  have hb : env "b" ≠ 0 := by tauto
  have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b", env "n"] ≠ 0 := by tauto
  have hn : env "n" ≠ 0 := by tauto
  have hd : ∀ᶠ w in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined w (env "n") := hF.mono fun w hw => by
    simp only [rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts] at hw
    slope_values [rubi01_01_03_02Rule002XPowerOverBinomialClosedForm] at hw
    exact hw.2.1
  exact ⟨hd.mono fun w hw => by
      slope_values [rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts]
      exact ⟨by tauto, hw⟩,
    ((((hasNonzeroDerivativeNear_power hn hd).const_mul hb).const_add (env "a")).const_mul hk).congr fun v => by
      simp [exprValue, evalWithPowers, evalArgumentsWithPowers]⟩

/-- Instance: `a = -2`, `b = k(a,b,n) = 1`, `n = 2`, `m = 1`, near `x = 1+I`. -/
theorem rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.heads rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.heads, AllHeadsHaveMeaning], fun E _ => ⟨rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.body rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.offCutComplex) rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts.result
  intro env hc t ht
  have hF := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear ht
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_01_03_02Rule002XPowerOverBinomialClosedFormAwayFromBranchCuts, rubi01_01_03_02Rule002XPowerOverBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b, n] = k at *
  obtain ⟨hm, ⟨kd, k0⟩, -, -, b0, n0⟩ := hc
  have hs := hC.2.self_of_nhds
  refine ⟨⟨⟨⟨kd, hF.2.1⟩, hC.2.mono fun w hw => show _ from Complex.slitPlane_ne_zero hw⟩, .inl ⟨b0, n0⟩⟩, ?_⟩
  simp only [show ∀ w, (FieldInterpretation.complex.withHeadInterpretation E).ln w = Complex.log w from fun _ => rfl]
  simpa only [mul_inv, mul_comm b⁻¹ n⁻¹] using hasDerivAt_scaled_binomial_log (InterpretationLaws.complexWithHeads E).pow
    b0 n0 k0 (by simpa only [sub_eq_add_neg] using hm) hF.2.1.self_of_nhds (Complex.hasDerivAt_log hs)

end

end OSR.Rubi
