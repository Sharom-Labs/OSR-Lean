module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.C4.S4_1_7.Proofs3
public import OSR.Rubi.C4.S4_1_7.Stated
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

/-! # Rubi section 4.1.7: an identity between the integrands -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule60_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions rule60.body rule60.result rule60.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule60, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨M, hM⟩, -, ⟨N, hN⟩⟩ := hc
  obtain rfl : m = ((2 * M : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM
  obtain ⟨h1, h2, h3⟩ := hF
  have c0 := L.pow.ne_zero _ _ h1
  have q : 1 + -1 * I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by linear_combination -L.fn.sq (e + f * x)
  have hM' : ((2 * M : ℤ) : 𝕜) * 2⁻¹ = (M : 𝕜) := hM
  rw [q, hM', L.pow.pow_int, L.pow.pow_int]
  refine ⟨⟨L.pow.int_defined _ M (pow_ne_zero 2 c0), h2, h3⟩, ?_⟩
  rw [zpow_mul]
  norm_cast

theorem rule60_fractional_complex : rule60.HoldsF .complex := rule60_linear Laws.complex

end OSR.Rubi.S4_1_7
