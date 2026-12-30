module

public import OSR.Rubi.Chapter03.Section03_05.ProofsComplexRadicalLogsByDirectSlope
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.FractionalPower.WithExt

@[expose] public noncomputable section

/-! # Stationary complex radical logarithms and exact chart coverage -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev logRadicalStationaryConditions (weighted : Bool) : List Condition :=
  [.eq (foldV "e") (.int 0), .or (.eq (foldV "f") (.int 0)) (.eq (foldV "b") (.int 0)),
    .or (.eq (foldV "f") (.int 0)) (.eq (foldV "c") (.int 0))] ++ logRadicalOrder weighted

def logRadicalAtStationaryArgument (r : CalculusRule) (weighted : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "AtStationaryArgument", shape := .antideriv, integrals := [], excluded := [],
    offCutReal := [], offCutComplex := [], conditions := logRadicalStationaryConditions weighted
    result := foldM (logRadicalPrimitiveWeight weighted) (foldLog logRadicalU) }

local macro "complex_log_radical" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Complex.cpow_natCast, intValue?_eq_some_iff, PrincipalDomain.complex,
    foldSource, foldWithWeight, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, -eventually_and] $[$l]?)

private theorem log_radical_stationary_complex (weighted : Bool) :
    (logRadicalAtStationaryArgument (foldSource weighted) weighted).HoldsForAllExponentsWithHeads [] .complex := by
  let r := logRadicalAtStationaryArgument (foldSource weighted) weighted
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let D := HasValueOffCuts I P .complex r.varyingVariables
  let C := ConditionHoldsWithPrincipalValues I P .complex
  change r.HoldsOnDomainOffBranchCuts I P D C []
  refine ⟨by simp, by simp [r, logRadicalAtStationaryArgument], ?_⟩
  change r.HoldsOnDomain I P D C r.body
  have hx : r.x = "x" := by cases weighted <;> rfl
  simp only [CalculusRule.HoldsOnDomain, r, logRadicalAtStationaryArgument]
  change ∀ env, (∀ k ∈ logRadicalStationaryConditions weighted, C env k) → ∀ t,
    (∀ᶠ y in 𝓝 t, D (Function.update env (foldSource weighted).x y) (foldSource weighted).body) → _
  rw [show (foldSource weighted).x = "x" from hx]
  intro env hc t hF
  have he : env "e" = 0 := by
    have H := hc (.eq (foldV "e") (.int 0)) (by simp [logRadicalStationaryConditions])
    complex_log_radical [C, I, P] at H
    exact H
  have hfb : env "f" = 0 ∨ env "b" = 0 ∧ env "c" = 0 := by
    by_cases h : env "f" = 0
    · exact Or.inl h
    · right
      have hB := hc (.or (.eq (foldV "f") (.int 0)) (.eq (foldV "b") (.int 0)))
        (by simp [logRadicalStationaryConditions])
      have hC := hc (.or (.eq (foldV "f") (.int 0)) (.eq (foldV "c") (.int 0)))
        (by simp [logRadicalStationaryConditions])
      complex_log_radical [C, I, P, h] at hB hC
      exact ⟨hB, hC⟩
  have hm : weighted = true → env "m" ≠ -1 := by
    intro hw
    have H := hc (.ne (foldV "m") (.int (-1))) (by simp [logRadicalStationaryConditions, logRadicalOrder, hw])
    complex_log_radical [C, I, P] at H
    exact H
  let U := logRadicalComplexU env
  have hu (y : ℂ) : U y = U t := by
    rcases hfb with h | ⟨hb, hc⟩
    · simp [U, logRadicalComplexU, he, h]
    · simp [U, logRadicalComplexU, logRadicalComplexQ, he, hb, hc]
  have hRead (y : ℂ) (hy : D (Function.update env "x" y) (foldSource weighted).body) := by
    have h2 : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → y ≠ 0) := ⟨2, by norm_num, by norm_num⟩
    have hv : HasValueOffCuts I P .complex (foldSource weighted).varyingVariables
      (Function.update env (foldSource weighted).x y) (foldSource weighted).body := by
      cases weighted <;> exact hy
    exact written_radical_log_values E weighted env y hv
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with y hy
    have H := hRead y hy
    have h2 : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → y ≠ 0) := ⟨2, by norm_num, by norm_num⟩
    have hS := H.1
    have hU := H.2.1
    cases weighted
    · complex_log_radical [D, I, P, r, logRadicalAtStationaryArgument, logRadicalPrimitiveWeight,
        logRadicalU, logRadicalQ, logRadicalRoot, logRadicalComplexU, logRadicalComplexQ, hS, hU, h2]
    · let L := PowerDerivativeLaws.complexWithHeads E
      have hg := left_ne_zero_of_mul (L.ne_zero _ _ (H.2.2 rfl))
      have hm' : env "m"+1 ≠ 0 := fun h => hm rfl (eq_neg_of_add_eq_zero_left h)
      have hshift : P.powDefined (env "g"*y) (env "m"+1) := by simpa using L.shift_defined _ _ 1 (H.2.2 rfl)
      complex_log_radical [D, I, P, r, logRadicalAtStationaryArgument, logRadicalPrimitiveWeight,
        logRadicalU, logRadicalQ, logRadicalRoot, logRadicalComplexU, logRadicalComplexQ, hS, hU, h2, hg, hm']
      simpa [P, PowerExtension.complexWithHeads, hg] using hshift
  · let A (y : ℂ) := if weighted then (env "g"*y)^(env "m"+1)/(env "g"*(env "m"+1)) else y
    let W := logRadicalComplexWeight weighted env
    have ha : HasDerivAt A (W t) t := by
      cases weighted
      · exact hasDerivAt_id t
      · exact hasDerivAt_complex_log_weight_primitive E ((hRead t hF.self_of_nhds).2.2 rfl) (hm rfl)
    have H : HasDerivAt (fun y => A y * Complex.log (U y)) (W t * Complex.log (U t)) t :=
      (ha.mul_const _).congr_of_eventuallyEq (.of_forall fun y => by change A y * Complex.log (U y) = A y * Complex.log (U t); rw [hu])
    cases weighted <;> simpa [I, P, A, U, W, logRadicalComplexWeight, logRadicalComplexU, logRadicalComplexQ,
      logRadicalPrimitiveWeight, logRadicalU, logRadicalQ, logRadicalRoot, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Function.update, Complex.cpow_natCast, foldSource,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction] using H

/-- The three complex charts exhaust the portion of the written source that
admits a local primitive. Points on the moving logarithm cut are not lost by
these conditions: no primitive exists there. -/
theorem log_radical_complex_charts_cover_local_primitives (E : HeadInterpretation ℂ) (weighted : Bool)
    (env : String → ℂ) (t : ℂ) (h : (CoverageReading.complex E).SourceAt (foldSource weighted) env t)
    (hl : logRadicalComplexU env t ∈ Complex.slitPlane ∨
      (∀ᶠ y in 𝓝 t, logRadicalComplexU env y = logRadicalComplexU env t)) :
    ∃ r ∈ [logRadicalComplexChart (foldSource weighted) false weighted,
      logRadicalComplexChart (foldSource weighted) true weighted,
      logRadicalAtStationaryArgument (foldSource weighted) weighted],
      (CoverageReading.complex E).AppliesAt r env t := by
  let S := CoverageReading.complex E
  let p := foldSource weighted
  let U := logRadicalComplexU env
  let Δ := env "b"^2 - 4*env "a"*env "c"
  have hE : S.condition env logRadicalSelection :=
    h.1 _ (by cases weighted <;> simp [p, foldSource,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted])
  have he : env "e"^2 = env "c"*env "f"^2 := by
    apply eq_of_sub_eq_zero
    simpa [S, CoverageReading.complex, evalWithPowers, PowerExtension.complexWithHeads,
      Complex.cpow_natCast, sub_eq_add_neg] using hE.2.2
  have hM (k : Condition) (hk : k ∈ logRadicalOrder weighted) : S.condition env k := by
    cases weighted
    · simp [logRadicalOrder] at hk
    · obtain rfl := List.mem_singleton.1 hk
      exact h.1 _ (by simp [p, foldSource, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted])
  have stationary (he0 : env "e" = 0) (hfbc : env "f" = 0 ∨ env "b" = 0 ∧ env "c" = 0) :
      S.AppliesAt (logRadicalAtStationaryArgument p weighted) env t := by
    refine ⟨?_, ?_⟩
    · intro k hk
      change k ∈ logRadicalStationaryConditions weighted at hk
      rcases List.mem_append.1 hk with hk | hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · complex_log_radical [S, he0]
        · complex_log_radical [S]; exact hfbc.imp_right And.left
        · complex_log_radical [S]; exact hfbc.imp_right And.right
      · exact hM k hk
    · cases weighted <;> exact h.2
  have moving (repeated : Bool)
      (hA : if repeated then env "e" ≠ 0 ∧ Δ = 0 else env "f" ≠ 0 ∧ Δ ≠ 0) :
      S.AppliesAt (logRadicalComplexChart p repeated weighted) env t := by
    let r := logRadicalComplexChart p repeated weighted
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    have hx : r.x = "x" := by cases weighted <;> rfl
    have hx' : p.x = "x" := hx
    have hv : r.varyingVariables = p.varyingVariables := by cases weighted <;> rfl
    have hqParam : env "a" ≠ 0 ∨ env "b" ≠ 0 ∨ env "c" ≠ 0 := by
      by_contra h
      have ⟨ha, hb, hc⟩ : env "a" = 0 ∧ env "b" = 0 ∧ env "c" = 0 := by simpa using h
      cases repeated
      · exact hA.2 (by simp [Δ, ha, hb, hc])
      · exact (pow_ne_zero 2 hA.1) (he.trans (by rw [hc, zero_mul]))
    have hV := h.2.mono fun y hy => written_radical_log_values E weighted env y hy
    have hq := nonzero_quadratic_at_written_complex_point hqParam (hV.mono fun _ hy => hy.1)
    have hs : logRadicalComplexCut repeated env t ∈ Complex.slitPlane := by
      cases repeated
      · rcases hl with hz | hc
        · exact hz
        · have hD := (hasDerivAt_const t (U t)).congr_of_eventuallyEq hc
          have h0 := (complex_radical_log_slope E env hq).unique hD
          exact False.elim (regular_complex_radical_log_slope_ne env hq hA.1 hA.2 hV.self_of_nhds.2.1 he h0)
      · exact (repeated_complex_radical_log_cut_iff E env hq hA.1 hA.2 he).2 hl
    have hCont := (complex_radical_log_chart_local E repeated env hq hV.self_of_nhds.2.1 he hA).2.1
    have hQ : ContinuousAt (logRadicalComplexQ env) t := by fun_prop
    refine ⟨?_, ?_⟩
    · intro k hk
      change k ∈ logRadicalChartConditions repeated weighted at hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hE
      · rcases List.mem_append.1 hk with hk | hk
        · cases repeated <;> simp [List.mem_cons] at hk
          · rcases hk with rfl | rfl
            · complex_log_radical [S]; exact hA.1
            · have h0 : env "b" ^ 2 - 4*env "a"*env "c" ≠ 0 := hA.2
              have h2 : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → env "b" ≠ 0) := ⟨2, by norm_num, by norm_num⟩
              complex_log_radical [S, h0, h2]
          · rcases hk with rfl | rfl
            · complex_log_radical [S]; exact hA.1
            · have h0 : env "b" ^ 2 - 4*env "a"*env "c" = 0 := hA.2
              have h2 : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → env "b" ≠ 0) := ⟨2, by norm_num, by norm_num⟩
              complex_log_radical [S, h0, h2]
        · exact hM k hk
    · have hV := h.2
      change (∀ᶠ y in 𝓝 t, HasValueOffCuts I P .complex r.varyingVariables (Function.update env r.x y)
        (undefinedOnBranchCutsOf r.body [logRadicalChartCutExpr repeated]))
      rw [hx, hx'] at *
      filter_upwards [hV, hQ.eventually (Complex.isOpen_slitPlane.mem_nhds hq),
        hCont.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with y hy hqy hsy
      have hbody : HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" y) r.body := by
        rw [hv]; exact hy
      refine hasValueOffCuts_undefinedOnBranchCutsOf hbody (fun e h => ?_)
      obtain rfl := List.mem_singleton.1 h
      have he0 (h : repeated = true) : env "e" ≠ 0 := by subst repeated; exact hA.1
      obtain ⟨hD, heq⟩ := complex_radical_cut_expr_domain E repeated weighted env y hqy he0
      exact ⟨hD, heq ▸ hsy⟩
  by_cases hf : env "f" = 0
  · have he0 : env "e" = 0 := by simpa [hf] using he
    exact ⟨_, by simp [p], stationary he0 (Or.inl hf)⟩
  · by_cases hΔ : Δ = 0
    · by_cases he0 : env "e" = 0
      · have hc : env "c" = 0 := (mul_eq_zero.mp (show env "c"*env "f"^2 = 0 by rw [← he, he0, zero_pow (by norm_num)])).resolve_right (pow_ne_zero 2 hf)
        have hb : env "b" = 0 := by simpa [Δ, hc] using hΔ
        exact ⟨_, by simp [p], stationary he0 (Or.inr ⟨hb, hc⟩)⟩
      · exact ⟨_, by simp [p], moving true ⟨he0, hΔ⟩⟩
    · exact ⟨_, by simp [p], moving false ⟨hf, hΔ⟩⟩

/-- A stationary logarithm may use its principal value even on the log cut. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument : CalculusRule :=
  { logRadicalAtStationaryArgument rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted false with
    id := "integration.rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:16"
    shape := .antideriv
    conditions := logRadicalStationaryConditions false }

def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument.heads : List HeadSemantics := []

theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument_holds_complex :
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument.heads .complex :=
  log_radical_stationary_complex false

/-- Every written source germ that admits an antiderivative is covered. -/
theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted_local_primitives_covered_complex
    (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (hs : (CoverageReading.complex E).SourceAt rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted env t)
    (hp : ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 t, HasDerivAt F
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" z) rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.body) z) :
    ∃ r ∈ [rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope,
      rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument],
      (CoverageReading.complex E).AppliesAt r env t := by
  have h := (log_radical_written_complex_local_primitive_iff E false env t hs).1 hp
  obtain ⟨r, hr, ha⟩ := log_radical_complex_charts_cover_local_primitives E false env t hs h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope, List.mem_cons_self, ha⟩
  · exact ⟨rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot, List.mem_cons_of_mem _ List.mem_cons_self, ha⟩
  · exact ⟨rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), ha⟩

/-- A stationary logarithm may use its principal value even on the log cut. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument : CalculusRule :=
  { logRadicalAtStationaryArgument rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted true with
    id := "integration.rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:18"
    shape := .antideriv
    conditions := logRadicalStationaryConditions true }

def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument.heads : List HeadSemantics := []

theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument_holds_complex :
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument.heads .complex :=
  log_radical_stationary_complex true

/-- Every written source germ that admits an antiderivative is covered. -/
theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted_local_primitives_covered_complex
    (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (hs : (CoverageReading.complex E).SourceAt rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted env t)
    (hp : ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 t, HasDerivAt F
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" z) rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.body) z) :
    ∃ r ∈ [rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope,
      rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument],
      (CoverageReading.complex E).AppliesAt r env t := by
  have h := (log_radical_written_complex_local_primitive_iff E true env t hs).1 hp
  obtain ⟨r, hr, ha⟩ := log_radical_complex_charts_cover_local_primitives E true env t hs h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexDirectSlope, List.mem_cons_self, ha⟩
  · exact ⟨rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByComplexRepeatedRoot, List.mem_cons_of_mem _ List.mem_cons_self, ha⟩
  · exact ⟨rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtStationaryArgument, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), ha⟩

end OSR.Rubi
