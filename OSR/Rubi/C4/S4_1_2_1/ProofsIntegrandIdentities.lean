module

public import OSR.Rubi.C4.S4_1_2_1.Proofs2
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.1: integrands rewritten by an identity -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule47_source_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47_source.conditions rule47_source.body rule47_source.result rule47_source.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule47_source, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, h0⟩ := hF
  obtain ⟨S0, D0⟩ := mul_ne_zero_iff.1 h0
  have hS := L.root_sq _ hr
  generalize I.root (a + b * I.sin (e + f * x)) 2 = S at *
  generalize I.sin (e + f * x) = s at *
  have hN := hc.1
  refine ⟨by tauto, ?_⟩
  obtain ⟨N, hd⟩ : ∃ N, N = b * c + -1 * a * d := ⟨_, rfl⟩
  rw [← hd] at hN ⊢
  field_simp
  exact ⟨⟨hN, hN⟩, by linear_combination -d * hS - hd⟩

theorem rule47_source_fractional_real : rule47_source.HoldsF .real := rule47_source_linear Laws.real

theorem rule47_source_fractional_complex : rule47_source.HoldsF .complex := rule47_source_linear Laws.complex

end OSR.Rubi.S4_1_2_1
