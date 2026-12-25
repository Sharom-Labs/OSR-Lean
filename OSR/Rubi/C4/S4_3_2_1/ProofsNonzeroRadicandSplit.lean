module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rule
public import OSR.Rubi.C4.S4_3_2_1.StatedNonzeroRadicandSplit
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.IsolatedSumZeros
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.3.2.1: a split of the square root of c + d tan(e + f x) -/

namespace OSR.Rubi.S4_3_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule44_source_nonzero_radicand_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule44_source_nonzero_radicand.conditions rule44_source_nonzero_radicand.body rule44_source_nonzero_radicand.excluded := by
  intro env hcs t hF e he
  have hc := L.conds_of hcs
  simp only [rule44_source_nonzero_radicand, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_source, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z] at hc
  slope_values [rule44_source_nonzero_radicand] at hc
  obtain rfl := List.mem_singleton.1 he
  have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
    by_contra! h
    exact hc.2.2.1 (by rw [h.1, h.2]; ring)
  have h := isolated_cosine_add_sine L (c := env "c") (d := env "d") (e := env "e") (f := env "f") hc.2.2.1 (by tauto) t
  filter_upwards [h, nhdsWithin_le_nhds hF] with v hv hD
  have hT : I.tanDefined (env "e" + env "f" * v) := by
    simp [rule44_source_nonzero_radicand, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_source, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z, DefinedF, evalF] at hD
    tauto
  have c0 := L.fn.tan_ne _ hT
  have h0 : env "c" + env "d" * I.tan (env "e" + env "f" * v) ≠ 0 := by
    intro h3
    apply hv
    rw [L.fn.tan_eq] at h3
    field_simp at h3
    linear_combination h3
  exact ⟨by simpa [DefinedF, evalF] using hT, by simpa [evalF] using h0⟩

theorem rule44_source_nonzero_radicand_reduction {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44_source_nonzero_radicand.conditions (away rule44_source_nonzero_radicand.body rule44_source_nonzero_radicand.excluded) rule44_source_nonzero_radicand.result rule44_source_nonzero_radicand.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule44_source_nonzero_radicand, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_source, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z, away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, -, f0⟩ := hc
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h1 (by rw [(pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination h2)]; ring)
  obtain ⟨⟨⟨hT, hX⟩, -, hY⟩, -, y0⟩ := hF
  have y1 := L.root_sq _ hY
  have r0 : I.root (c + d * I.tan (e + f * x)) 2 ≠ 0 := fun h => y0 (by rw [← y1, h]; ring)
  refine ⟨⟨⟨⟨hT, hX⟩, ⟨hT, hY⟩, r0⟩, ⟨⟨hT, hX⟩, hT⟩, ⟨hT, hY⟩, r0⟩, ⟨a0, a0⟩, ?_⟩
  generalize I.root (a + b * I.tan (e + f * x)) 2 = X
  generalize I.root (c + d * I.tan (e + f * x)) 2 = Y at *
  linear_combination (norm := (field_simp; ring)) (-X / Y) * y1

theorem rule44_source_nonzero_radicand_v2fractional_complex : CRule.HoldsFX rule44_source_nonzero_radicand.heads rule44_source_nonzero_radicand .complex :=
  ⟨by simp [Supported, rule44_source_nonzero_radicand.heads], fun E _ => ⟨rule44_source_nonzero_radicand_isolated (Laws.complexWith E), rule44_source_nonzero_radicand_reduction (Laws.complexWith E)⟩⟩

end OSR.Rubi.S4_3_2_1
