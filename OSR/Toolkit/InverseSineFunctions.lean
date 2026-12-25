module

public import OSR.Toolkit.InverseSecantFunctions

@[expose] public section
noncomputable section

/-! # The inverse sine and cosine of a function over ℝ

`arcsin u` and `arccos u` for a differentiable `u` that is constant on no interval: the points with
`u² = 1`, where they need not have a derivative, contain no interval. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- `v(x) f (u(x))`. -/
abbrev vTimesInverseFunctionOfU (f : UnaryOperation) : Expr := .app2 .mul (.fn "v" (.args [.var "x"])) (.app1 f innerU)

/-- `1 - u²`. -/
abbrev oneMinusUSquared : Expr := .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow innerU (.int 2)))

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem innerU_defined {f : UnaryOperation} (ho : f = .arcsin ∨ f = .arccos) {env : String → 𝕜} {v : 𝕜}
    (h : DefinedWithPowers I P (Function.update env "x" v) (.app1 f innerU)) :
    I.ext.fnDefined "u" [v] ∧ I.fnDefined f (I.ext.fn "u" [v]) := by
  rcases ho with rfl | rfl <;> simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using h

theorem defined_vTimesInverseFunctionOfU {f : UnaryOperation} {F : Expr} (ho : f = .arcsin ∨ f = .arccos) (hF : containsSubterm (.app1 f innerU) F = true)
    (hv : containsSubterm (.fn "v" (.args [.var "x"])) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedWithPowers I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (vTimesInverseFunctionOfU f) := by
  have h1 := innerU_defined ho ((definedWithPowers_of_containsSubterm F hF).1 h)
  have h2 := (definedWithPowers_of_containsSubterm F hv).1 h
  simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers] at h2
  rcases ho with rfl | rfl <;>
  · simp [Defined, DefinedArguments, evalArguments, eval]
    exact ⟨h2, h1⟩
end

theorem branchCutsAreThin_innerU_real {E : HeadInterpretation ℝ} {f : UnaryOperation} {F g : Expr} {cs : List Condition}
    (ho : f = .arcsin ∨ f = .arccos) (hF : containsSubterm (.app1 f innerU) F = true)
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (hf : ∀ y, (FieldInterpretation.real.withHeadInterpretation E).fnDefined f y → -1 ≤ y ∧ y ≤ 1)
    (hg : ∀ env v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) F →
      Defined (FieldInterpretation.real.withHeadInterpretation E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerFunctionConditions g, c ∈ cs)
    (hl : hasOnlyIntegerLiteralExponents g = true := by first | rfl | assumption) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" cs F [oneMinusUSquared] := by
  intro env hc t ht
  have L := InterpretationLaws.realWithHeads E
  have h1 := ht.mono fun v hv => innerU_defined ho ((definedWithPowers_of_containsSubterm F hF).1 hv)
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) (D.mono fun _ h => h.continuousAt)
    (h1.mono fun v hv => hf _ hv.2) N).and_eventually
    (eventually_eventually_nhds.2 (ht.and h1))).mono fun s hs => (hs.1.and hs.2).mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2.1, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨⟨h4, h5⟩, -, h6, -⟩ := hv
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using h6, ?_⟩
  have h8 : 0 < 1 - (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] ^ 2 := by nlinarith
  refine h8.trans_eq ?_
  simp [evalWithPowers, evalArgumentsWithPowers, L.pow.pow_two, sub_eq_add_neg]

theorem definedWithPowers_and_one_sub_u_sq_ne_zero_real {E : HeadInterpretation ℝ} {env : String → ℝ} {F : Expr}
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (undefinedOnBranchCutsOf F [oneMinusUSquared])) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env F ∧ 1 - E.fn "u" [env "x"] ^ 2 ≠ 0 := by
  refine ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h).imp id fun h => ?_
  have h1 := (h _ (List.mem_singleton_self _)).2
  simp [evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.realWithHeads E).pow.pow_two] at h1
  intro h2
  change |E.fn "u" [env "x"]| < 1 at h1
  have h3 := (sq_lt_one_iff_abs_lt_one (E.fn "u" [env "x"])).2 h1
  linarith

end OSR.Toolkit
