module

public import OSR.Rubi.Chapter03.Section03_05.ProofsLogarithmsByPartsOnComposedCharts
public import OSR.Rubi.Chapter03.Section03_05.ProofsProductsOfLogarithmsOnComposedCharts
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.WithExt
import OSR.Toolkit.RecoverSharedSlope

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The composed product slope must agree with the sum of written logarithmic slopes.
Neither the weight nor a stationary product alone removes the need for the two residuals. -/
theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_composed_slope_necessary
    {E : HeadInterpretation ℂ} (env : String → ℂ) (cs : List Condition)
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E))
    (H : SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.result
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.integrals)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c)
    {t : ℂ} (hF : ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" z)
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body) :
    ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ (fun x => E.fn "v" [x]) z ∧
      DifferentiableAt ℂ (fun x => E.fn "w" [x]) z ∧
      HasDerivAt (fun x => Complex.log (E.fn "v" [x]) * Complex.log (E.fn "w" [x]))
      (Complex.log (E.fn "w" [z]) * (deriv (fun x => E.fn "v" [x]) z * (E.fn "v" [z])⁻¹) +
       Complex.log (E.fn "v" [z]) * (deriv (fun x => E.fn "w" [x]) z * (E.fn "w" [z])⁻¹)) z := by
  let r := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts
  have hl : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2 := by
    intro i hi
    simp only [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  filter_upwards [eventually_eventually_nhds.2 hF] with z hz
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  obtain ⟨Φ, hΦz, hΦ⟩ := exists_shared_affine_primitives (I := I) (P := P) hl env z (fun _ => 1)
  have a := hΦ r.integrals[0] (by simp [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts])
  have b := hΦ r.integrals[1] (by simp [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts])
  have c := hΦ r.integrals[2] (by simp [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts])
  have hr := H env hc z hz Φ hΦ
  have h := hr.2.2
  have hbDom := (hr.1 r.integrals[1] (by simp [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts])).self_of_nhds
  have hcDom := (hr.1 r.integrals[2] (by simp [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts])).self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  have hval : ∀ (f : ℂ → ℂ) (x : ℂ), E.bind ⟨"calculus1", "diff"⟩ [f] [x] = deriv f x := rd.val
  simp [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, P, K.pow_neg_one,
    evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hval, hlog, hext,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments,
    hΦz] at a b c h
  simp only [I, hlog, hext, hval] at a b c

  simp [r, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, I, P, K.pow_neg_one,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, rd.dom, evalBodies, evalBodiesAsFunctions, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, hlog, hext] at hbDom hcDom
  have hdom (f : PartialFunction ℂ) (x : ℂ) : E.bindDefined ⟨"calculus1", "diff"⟩ [f] [x] ↔
      (∀ᶠ v in 𝓝 x, f.dom v) ∧ DifferentiableAt ℂ f.val x := rd.dom f x
  exact ⟨((hdom _ _).1 hbDom.1.2.2).2, ((hdom _ _).1 hcDom.1.2.2).2, by
    have hb := b.fun_add c
    refine hasDerivAt_shared_factor_of_unit_primitive a (hΦz "I1") (hb.congr_deriv (by ring)) ?_
    apply (h.congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg]; ring)).congr_deriv
    ring⟩

/-- The single composed logarithm must have the written slope on the source neighborhoods.
The conclusion applies to the copies with and without the printed differentiability test. -/
theorem rubi03_05Rule037FunctionTimesLogOfFunctionByParts_composed_slope_necessary
    {E : HeadInterpretation ℂ} (env : String → ℂ) (cs : List Condition)
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E))
    (ints : List (String × Expr))
    (hgroup : ints = rubi03_05Rule037FunctionTimesLogOfFunctionByParts.integrals ∨
      ints = rubi03_05Rule038FunctionTimesLogOfFunctionByParts.integrals)
    (H : SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs
      rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body
      rubi03_05Rule037FunctionTimesLogOfFunctionByParts.result
      ints)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c)
    {t : ℂ} (hF : ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" z)
      rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body) :
    ∀ᶠ z in 𝓝 t, HasDerivAt (fun x => Complex.log (E.fn "u" [x]))
      (deriv (fun x => E.fn "u" [x]) z * (E.fn "u" [z])⁻¹) z := by
  let r : CalculusRule := { rubi03_05Rule037FunctionTimesLogOfFunctionByParts with integrals := ints }
  rcases hgroup with hg | hg
  all_goals
    have hl : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2 := by
      intro i hi
      simp only [r, hg, rubi03_05Rule037FunctionTimesLogOfFunctionByParts, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> (rw [show r.integrals = ints from rfl, hg]; rfl)
    filter_upwards [eventually_eventually_nhds.2 hF] with z hz
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    obtain ⟨Φ, hΦz, hΦ⟩ := exists_shared_affine_primitives (I := I) (P := P) hl env z (fun _ => 1)
    have hlen : r.integrals.length = 2 := by
      simp [r, hg, rubi03_05Rule037FunctionTimesLogOfFunctionByParts, rubi03_05Rule038FunctionTimesLogOfFunctionByParts]
    have a := hΦ (r.integrals[0]'(by simp [hlen])) (List.getElem_mem _)
    have b := hΦ (r.integrals[1]'(by simp [hlen])) (List.getElem_mem _)
    have h := (H env hc z hz Φ hΦ).2.2
    have K := PowerDerivativeLaws.complexWithHeads E
    have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
    have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
    have hval : ∀ (f : ℂ → ℂ) (x : ℂ), E.bind ⟨"calculus1", "diff"⟩ [f] [x] = deriv f x := rd.val
    simp [r, hg, rubi03_05Rule037FunctionTimesLogOfFunctionByParts, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, P, K.pow_neg_one,
      evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hval, hlog, hext,
      evalBodies, evalBodiesAsFunctions, eval, evalArguments,
      hΦz] at a b h
    simp only [I, hlog, hext, hval] at a b

    refine hasDerivAt_shared_factor_of_unit_primitive a (hΦz "I1") (b.congr_deriv (by ring)) ?_
    apply (h.congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv
    ring

/-- On a source with a nonempty neighborhood, pointwise preservation of the local domain and
values is enough to satisfy the registered `rewrites` predicate. -/
private theorem source_rewrite_condition {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.rewrites]) {env : String → ℂ} {F G : Expr}
    (hsome : ∃ t, ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" z) F)
    (h : ∀ t, (∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" z) F) →
      ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" z) G ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" z) F =
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" z) G) :
    ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (.pred Heads.rewritesSymbol "x" (.args [F, G]) .nil) := by
  obtain ⟨t, ht⟩ := hsome
  have hr := hE Heads.rewrites List.mem_cons_self _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.rewrites, Heads.rewritesMeaning, Heads.rewritesSymbol] at hr
  exact ⟨trivial, ⟨⟨t, ht.self_of_nhds⟩, ⟨t, (h t ht).self_of_nhds.1⟩, trivial⟩, (hr _ _).2 h⟩

/-- The single-logarithm variant requires no more than the written formula itself, provided the
source is defined on a nonempty neighborhood. `cs` also allows the printed differentiability test
of release rule 38 and archive rule 42, which group a residual product differently. -/
theorem rubi03_05Rule037FunctionTimesLogOfFunctionByParts_composed_condition_necessary
    {E : HeadInterpretation ℂ} (env : String → ℂ) (cs : List Condition)
    (hE : E.Admits HeadSemantics.complex [Heads.rewrites])
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E))
    (ints : List (String × Expr))
    (hgroup : ints = rubi03_05Rule037FunctionTimesLogOfFunctionByParts.integrals ∨
      ints = rubi03_05Rule038FunctionTimesLogOfFunctionByParts.integrals)
    (H : SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" cs rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body
      rubi03_05Rule037FunctionTimesLogOfFunctionByParts.result ints)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c)
    (hsome : ∃ t, ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" z) rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body) :
    ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env
      (Section03_05.logDerivativeOnSource rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body) := by
  apply source_rewrite_condition hE
  · simpa only [DefinedWithPowers, and_true, true_and] using hsome
  · intro t ht
    have hF : ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" z) rubi03_05Rule037FunctionTimesLogOfFunctionByParts.body :=
      ht.mono fun _ hz => hz.2
    have slope := rubi03_05Rule037FunctionTimesLogOfFunctionByParts_composed_slope_necessary env cs rd ints hgroup H hc hF
    have hn (z : ℂ) : FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := Iff.rfl
    have hd : ∀ᶠ z in 𝓝 t, E.fnDefined "u" [z] ∧ E.fn "u" [z] ≠ 0 := hF.mono fun x hx => by
      simpa [rubi03_05Rule037FunctionTimesLogOfFunctionByParts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, hn] using hx.2
    have hdom (f : PartialFunction ℂ) (x : ℂ) : E.bindDefined ⟨"calculus1", "diff"⟩ [f] [x] ↔
        (∀ᶠ v in 𝓝 x, f.dom v) ∧ DifferentiableAt ℂ f.val x := rd.dom f x
    filter_upwards [slope, eventually_eventually_nhds.2 hd] with x hx hdx
    simp [Section03_05.logU, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, hn, hdom, evalBodies, evalBodiesAsFunctions,
      eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, hdx, hx.differentiableAt,
      show FieldInterpretation.complex.ln = Complex.log from rfl]
    exact ⟨x, hdx.self_of_nhds⟩

/-- On a nonempty source, the product variant tests exactly the composed slope and the two
written residual domains. It need not impose separate branch-cut tests on the factors. -/
theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_composed_condition_necessary
    {E : HeadInterpretation ℂ} (env : String → ℂ) (cs : List Condition)
    (hE : E.Admits HeadSemantics.complex [Heads.rewrites])
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E))
    (H : SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" cs rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.result
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.integrals)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c)
    (hsome : ∃ t, ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" z)
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body) :
    ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env
      (Section03_05.slopeOnSource rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body
        (.app2 .mul (Section03_05.logFn "v") (Section03_05.logFn "w")) Section03_05.logProductSlope) := by
  apply source_rewrite_condition hE
  · simpa only [DefinedWithPowers, and_true, true_and] using hsome
  · intro t ht
    have hF : ∀ᶠ z in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" z) rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts.body :=
      ht.mono fun _ hz => hz.2
    have slope := rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts_composed_slope_necessary env cs rd H hc hF
    have hn (z : ℂ) : FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := Iff.rfl
    have hlog : FieldInterpretation.complex.ln = Complex.log := rfl
    have data : ∀ᶠ z in 𝓝 t, (E.fnDefined "v" [z] ∧ E.fn "v" [z] ≠ 0) ∧
        (E.fnDefined "w" [z] ∧ E.fn "w" [z] ≠ 0) := hF.mono fun x hx => by
      simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, hn] at hx
      exact ⟨hx.1.2, hx.2⟩
    have hdom (f : PartialFunction ℂ) (x : ℂ) : E.bindDefined ⟨"calculus1", "diff"⟩ [f] [x] ↔
        (∀ᶠ v in 𝓝 x, f.dom v) ∧ DifferentiableAt ℂ f.val x := rd.dom f x
    have hval : ∀ (f : ℂ → ℂ) (x : ℂ), E.bind ⟨"calculus1", "diff"⟩ [f] [x] = deriv f x := rd.val
    have K := PowerDerivativeLaws.complexWithHeads E
    filter_upwards [slope, eventually_eventually_nhds.2 data] with x hx hdx
    have hv := hdx.mono fun _ hy => hy.1.1
    have hw := hdx.mono fun _ hy => hy.2.1
    have hv0 := hdx.self_of_nhds.1.2
    have hw0 := hdx.self_of_nhds.2.2
    simp [Section03_05.logFn, Section03_05.diffAtX, Section03_05.logProductSlope, Section03_05.logSlope,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.withHeadInterpretation, hn, hdom, hval, K.pow_neg_one, evalBodies, evalBodiesAsFunctions,
      eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, hdx, hv, hw, hv0, hw0,
      hdx.self_of_nhds.1.1, hdx.self_of_nhds.2.1, hx.1, hx.2.1, hx.2.2.differentiableAt, hx.2.2.deriv, hlog]
    exact ⟨⟨x, hdx.self_of_nhds⟩, ⟨x, hv.self_of_nhds⟩, ⟨x, hw.self_of_nhds⟩⟩

end OSR.Rubi
