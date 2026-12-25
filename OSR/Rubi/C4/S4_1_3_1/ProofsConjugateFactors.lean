module

public import OSR.Rubi.C4.S4_1_3_1.Proofs1
public import OSR.Rubi.C4.S4_1_3_1.Stated
public import OSR.Toolkit.ConjugateRadicands
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.3.1: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi.S4_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule4_source_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4_source.conditions rule4_source.body rule4_source.result rule4_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4_source, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have hSA := L.root_sq _ hA
  have hSC := L.root_sq _ hC
  generalize I.root (a + b * I.sin (e + f * x)) 2 = R at *
  generalize I.root (c + d * I.sin (e + f * x)) 2 = T at *
  generalize I.sin (e + f * x) = s at *
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact A0 (pow_eq_zero_iff two_ne_zero |>.1 (hSA.trans (by rw [b0]; ring)))
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h2))
  have c0 : c ≠ 0 := by
    rintro rfl
    have d0 : d = 0 := (mul_eq_zero.1 (show a * d = 0 by linear_combination h1)).resolve_left a0
    exact C0 (pow_eq_zero_iff two_ne_zero |>.1 (hSC.trans (by rw [d0]; ring)))
  have d0 : d ≠ 0 := by
    rintro rfl
    exact c0 ((mul_eq_zero.1 (show b * c = 0 by linear_combination h1)).resolve_left b0)
  have n1 : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero a0) b0
  have n2 : 2 * c * d ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c0) d0
  refine ⟨⟨⟨hA, hC, C0⟩, hC, hA, A0⟩, ⟨n1, n2⟩, ?_⟩
  have key : (A * b + a * B) * (2 * a * b)⁻¹ * (a + b * s) + (B * c + A * d) * (2 * c * d)⁻¹ * (c + d * s) - (A + B * s) =
      (A * s * b * d + B * a * c) * (b * c + a * d) * (2 * a * b * c * d)⁻¹ := by field_simp; ring
  rw [h1, mul_zero, zero_mul, sub_eq_zero] at key
  rw [← key, ← hSA, ← hSC]
  generalize (2 * a * b)⁻¹ = X
  generalize (2 * c * d)⁻¹ = Y
  field_simp

theorem rule4_source_fractional_complex : rule4_source.HoldsF .complex := rule4_source_linear Laws.complex

theorem rule17_source_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17_source.conditions rule17_source.body rule17_source.result rule17_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17_source, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
  obtain ⟨-, h2, -⟩ := hc
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have hSA := L.root_sq _ hA
  have hSC := L.root_sq _ hC
  generalize I.root (a + b * I.sin (e + f * x)) 2 = R at *
  generalize I.root (c + d * I.sin (e + f * x)) 2 = T at *
  generalize I.sin (e + f * x) = s at *
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact A0 (pow_eq_zero_iff two_ne_zero |>.1 (hSA.trans (by rw [b0]; ring)))
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h2))
  refine ⟨⟨⟨⟨hA, hC⟩, h0⟩, hA, hC, C0⟩, ⟨b0, b0⟩, ?_⟩
  have key : (A * b + -1 * a * B) * b⁻¹ + B * b⁻¹ * (a + b * s) = A + B * s := by field_simp; ring
  rw [← key, ← hSA]
  generalize b⁻¹ = X
  field_simp

theorem rule17_source_fractional_complex : rule17_source.HoldsF .complex := rule17_source_linear Laws.complex

theorem rule20_source_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20_source.conditions rule20_source.body rule20_source.result rule20_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20_source, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
  obtain ⟨h1, -, -⟩ := hc
  obtain ⟨hA, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have hSA := L.root_sq _ hA
  generalize I.root (a + b * I.sin (e + f * x)) 2 = R at *
  generalize I.sin (e + f * x) = s at *
  refine ⟨⟨⟨hA, A0⟩, hA, C0⟩, ⟨h1, h1⟩, ?_⟩
  have key : (A * b + -1 * a * B) * (c + d * s) + (B * c + -1 * A * d) * (a + b * s) = (A + B * s) * (b * c + -1 * a * d) := by ring
  rw [← hSA] at key
  generalize b * c + -1 * a * d = N at *
  generalize c + d * s = D at *
  have N0 : N ≠ 0 := h1
  have D0 : D ≠ 0 := C0
  field_simp
  linear_combination key

theorem rule20_source_fractional_complex : rule20_source.HoldsF .complex := rule20_source_linear Laws.complex

end OSR.Rubi.S4_1_3_1
