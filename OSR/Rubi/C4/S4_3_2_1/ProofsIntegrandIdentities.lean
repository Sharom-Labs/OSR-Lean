module

public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_2_1.Stated4
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.3.2.1: integrands rewritten by an identity -/

namespace OSR.Rubi.S4_3_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule17_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, R0⟩ := hc
  obtain ⟨T0, ⟨-, h2⟩, S0⟩ := hF
  have two : (2 : 𝕜) * I.root (a ^ 2 + b ^ 2) 2 ≠ 0 := mul_ne_zero two_ne_zero R0
  refine ⟨⟨⟨⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨⟨h1, two⟩, h1, two⟩, ?_⟩
  field_simp
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_linear Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_linear Laws.complex

theorem listRule57_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule57.conditions listRule57.body listRule57.result listRule57.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, R0⟩ := hc
  obtain ⟨T0, ⟨-, h2⟩, S0⟩ := hF
  have two : (2 : 𝕜) * I.root (a ^ 2 + b ^ 2) 2 ≠ 0 := mul_ne_zero two_ne_zero R0
  refine ⟨⟨⟨⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨⟨h1, two⟩, h1, two⟩, ?_⟩
  field_simp
  ring

theorem listRule57_fractional_real : listRule57.HoldsF .real := listRule57_linear Laws.real

theorem listRule57_fractional_complex : listRule57.HoldsF .complex := listRule57_linear Laws.complex

end OSR.Rubi.S4_3_2_1
