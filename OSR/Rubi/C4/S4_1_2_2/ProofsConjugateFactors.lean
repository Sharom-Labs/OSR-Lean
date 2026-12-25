module

public import OSR.Rubi.C4.S4_1_2_2.Proofs1
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Toolkit.ConjugateRadicands
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.2: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi.S4_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule2_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  obtain ⟨hC, hS⟩ := hF
  have S0 := L.pow.ne_zero _ _ hS
  have d0 := left_ne_zero_of_mul S0
  have hS1 : P.powDefined (d * I.sin (e + f * x)) (n + 1) := by
    have := L.pow.shift_defined _ _ 1 hS
    rwa [Int.cast_one] at this
  refine ⟨⟨⟨hC, hS⟩, hC, hS1⟩, d0, ?_⟩
  have e1 : P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) n * (d * I.sin (e + f * x)) := by
    have := L.pow.pow_add_int (d * I.sin (e + f * x)) n 1 S0
    rwa [Int.cast_one, zpow_one] at this
  rw [e1]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (I.cos (e + f * x)) p = Y
  field_simp

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

end OSR.Rubi.S4_1_2_2
