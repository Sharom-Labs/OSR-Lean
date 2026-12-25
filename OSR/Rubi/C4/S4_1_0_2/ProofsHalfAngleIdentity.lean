module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.C4.S4_1_0_2.Proofs1
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegerPowerShift
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.0.2: an identity between the integrands -/

namespace OSR.Rubi.S4_1_0_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule12_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨N, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hF
  have q1 := L.pow.ne_zero _ _ h1
  have t0 := L.pow.ne_zero _ _ h3
  obtain ⟨a0, s0⟩ := mul_ne_zero_iff.1 q1
  have c0 := L.fn.tan_ne _ h2
  have d1 : P.powDefined (a * I.sin (e + f * x)) (m + N) := L.pow.shift_defined _ _ N h1
  have y0 := zpow_ne_zero N a0
  have z0 := zpow_ne_zero N c0
  rw [L.pow.pow_add_int _ _ _ q1, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.fn.tan_eq]
  refine ⟨⟨d1, L.pow.int_defined _ N c0, z0⟩, ⟨L.pow.int_defined _ N a0, y0⟩, ?_⟩
  rw [mul_zpow, mul_zpow, inv_zpow]
  generalize P.pow (a * I.sin (e + f * x)) m = X
  generalize a ^ N = Y at *
  generalize I.cos (e + f * x) ^ N = Z at *
  field_simp

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_linear Laws.complex

end OSR.Rubi.S4_1_0_2
