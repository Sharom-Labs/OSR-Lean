module

public import OSR.Toolkit.InverseSecantFunctions
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # `arccosh (u(x))` over ℝ

For a differentiable `u` that is constant on no interval, off the points with `u = 1`: there `arccosh (u)` need not have a
derivative. These points contain no interval. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- `u - 1`. -/
abbrev innerUMinusOne : Expr := .app2 .add (.int (-1)) innerU

theorem innerU_defined_of_arccosh_innerU_defined {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {env : String → 𝕜} {v : 𝕜}
    (h : DefinedWithPowers I P (Function.update env "x" v) (.app1 .arccosh innerU)) :
    I.ext.fnDefined "u" [v] ∧ I.fnDefined .arccosh (I.ext.fn "u" [v]) := by
  simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using h

theorem branchCutsAreThin_arccosh_u_real {E : HeadInterpretation ℝ} {F g : Expr} {cs : List Condition} (hF : containsSubterm (.app1 .arccosh innerU) F = true)
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (hg : ∀ env v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) F →
      Defined (FieldInterpretation.real.withHeadInterpretation E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerFunctionConditions g, c ∈ cs)
    (hl : hasOnlyIntegerLiteralExponents g = true := by first | rfl | assumption) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" cs F [innerUMinusOne] := by
  intro env hc t ht
  have h1 := ht.mono fun v hv => innerU_defined_of_arccosh_innerU_defined ((definedWithPowers_of_containsSubterm F hF).1 hv)
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions (PowerDerivativeLaws.realWithHeads E) dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  have h2 : ∀ᶠ v in 𝓝 t, 1 ≤ (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] := h1.mono fun _ h => h.2
  have D' : ∀ᶠ v in 𝓝 t, ContinuousAt (fun w => ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [w])⁻¹) v :=
    (D.and h2).mono fun v hv => hv.1.continuousAt.inv₀ (one_pos.trans_le hv.2).ne'
  have N' : ¬∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹ = ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t])⁻¹ :=
    fun h => N (h.mono fun v hv => inv_injective hv)
  refine ((frequently_mem_Ioo (a := 0) (b := 1) one_pos D'
    (h2.mono fun v hv => ⟨inv_nonneg.2 (one_pos.trans_le hv).le, inv_le_one_of_one_le₀ hv⟩) N').and_eventually
    (eventually_eventually_nhds.2 (ht.and h1))).mono fun s hs => (hs.1.and hs.2).mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2.1, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨⟨h4, h5⟩, -, h6, -⟩ := hv
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using h6, ?_⟩
  have h8 : 0 < -1 + (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] := by
    have := (inv_lt_one₀ (inv_pos.1 h4)).1 h5
    linarith
  refine h8.trans_eq ?_
  simp [evalWithPowers, evalArgumentsWithPowers]

/-- What the cut gives. -/
theorem defined_and_u_ne_one_away_from_arccosh_cut_real {E : HeadInterpretation ℝ} {env : String → ℝ} {F : Expr}
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (undefinedOnBranchCutsOf F [innerUMinusOne])) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env F ∧ -1 + E.fn "u" [env "x"] ≠ 0 := by
  refine ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h).imp id fun h => ?_
  have h1 := (h _ (List.mem_singleton_self _)).2
  simp only [evalWithPowers, evalArgumentsWithPowers] at h1
  change 0 < ((-1 : ℤ) : ℝ) + E.fn "u" [env "x"] at h1
  push_cast at h1
  exact h1.ne'

end OSR.Toolkit
