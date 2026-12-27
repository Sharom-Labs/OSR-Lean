module

public import OSR.Toolkit.NoInstance

@[expose] public section

/-!
# Rules whose two sides never both have a real value

A rule says that the integral of its body is its result.  Over ℝ this says nothing if no point has
a real value of the body and of the other side as well: of the result and of every integrand that
remains.  An example is `∫ u exp (n arccoth (a x)) = (-1)^(n/2) ∫ u exp (n arctanh (a x))`, where
the left side is real for `|a x| > 1` and the right side for `|a x| < 1`.  No further condition on
the parameters gives such a rule a real instance, so its statement over ℝ is neither proved nor
counted as refuted: `data/no-common-domain.tsv` lists it, and it is not applicable over ℝ.

`CalculusRule.NoCommonRealDomain hs r` is this criterion.  It takes the weakest reading of "has a value":
a remaining integral may have any value, and the powers may be integer powers (v1) or those of
`fractional_powers/1`.  `<rule>_no_common_real_domain` proves it, and the exporter checks that
every listed rule has this theorem.

A rule whose conditions have a sign test in the negative, such as `Not[GtQ[a, 0]]`, may meet the
criterion only because the test is read as `a ≤ 0`.  RUBI also uses the rule when it cannot decide
the sign, so such a rule does apply, and it does not belong in the list.
-/

namespace OSR.Calculus

open OSR OSR.FractionalPower Filter Topology

/-- The result and every remaining integrand of `r` have a value at `v`, for some values of the
remaining integrals.  `df` says where an expression is defined, and `ev` is its value. -/
def CalculusRule.ResultAndIntegrandsDefinedAt (r : CalculusRule) (ev : (String → ℝ) → Expr → ℝ) (df : (String → ℝ) → Expr → Prop)
    (env : String → ℝ) (v : ℝ) : Prop :=
  ∃ w : String → ℝ,
    (∀ s, s ∉ r.integrals.map (·.1) → w s = Function.update env r.x v s) ∧ df w r.result ∧
      ∀ i ∈ r.integrals, match r.substs.lookup i.1 with
        | some g => df (Function.update env r.x v) g ∧
            df (Function.update w r.x (ev (Function.update env r.x v) g)) i.2
        | none => df w i.2

/-- No point has a real value of the integrand of `r` and of the other side as well. -/
def CalculusRule.NoCommonRealDomain (hs : List HeadSemantics) (r : CalculusRule) : Prop :=
  ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs →
    (∀ env : String → ℝ, (∀ c ∈ r.conditions, c.Holds (FieldInterpretation.real.withHeadInterpretation E) env) → ∀ v : ℝ,
      Defined (FieldInterpretation.real.withHeadInterpretation E) (Function.update env r.x v) r.body →
        ¬ r.ResultAndIntegrandsDefinedAt (eval (FieldInterpretation.real.withHeadInterpretation E)) (Defined (FieldInterpretation.real.withHeadInterpretation E)) env v) ∧
    ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) → ∀ v : ℝ,
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env r.x v) r.body →
          ¬ r.ResultAndIntegrandsDefinedAt (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
            (DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)) env v

theorem CalculusRule.ResultAndIntegrandsDefinedAt.mono {r : CalculusRule} {ev ev' : (String → ℝ) → Expr → ℝ}
    {df df' : (String → ℝ) → Expr → Prop} {env : String → ℝ} {v : ℝ}
    (hd : ∀ env e, df env e → df' env e) (he : ∀ env e, df env e → ev' env e = ev env e)
    (h : r.ResultAndIntegrandsDefinedAt ev df env v) : r.ResultAndIntegrandsDefinedAt ev' df' env v := by
  obtain ⟨w, h1, h2, h3⟩ := h
  refine ⟨w, h1, hd _ _ h2, fun i hi => ?_⟩
  have h4 := h3 i hi
  revert h4
  cases r.substs.lookup i.1 with
  | none => exact hd _ _
  | some g => exact fun h4 => ⟨hd _ _ h4.1, by rw [he _ _ h4.1]; exact hd _ _ h4.2⟩

/-- One argument for both readings of a power. -/
theorem CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt {hs : List HeadSemantics} {r : CalculusRule}
    (h : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env c) → ∀ v : ℝ,
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) (Function.update env r.x v) r.body →
          ¬ r.ResultAndIntegrandsDefinedAt (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E))
            (DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E)) env v)
    (hp : ∀ c ∈ r.conditions, c.withoutPredicates = true := by decide) :
    r.NoCommonRealDomain hs :=
  fun E hE =>
    ⟨fun env hc v hv ho => h E hE env
        (fun c hm => conditionHoldsWithPowers_realDefinedAtZeroNaturalPowers_of_holds E env c (hp c hm) (hc c hm)) v
        ((definedWithPowers_realDefinedAtZeroNaturalPowers_of_defined E _ _).1 hv)
        (ho.mono (fun env e => (definedWithPowers_realDefinedAtZeroNaturalPowers_of_defined E env e).1)
          fun env e => (evalWithPowers_realDefinedAtZeroNaturalPowers_eq_eval E env e).1),
      fun env hc v hv ho => h E hE env (fun c hm => conditionHoldsWithPowers_realDefinedAtZeroNaturalPowers E env c (hp c hm) (hc c hm)) v
        ((definedWithPowers_realDefinedAtZeroNaturalPowers E _ _).1 hv)
        (ho.mono (fun env e => (definedWithPowers_realDefinedAtZeroNaturalPowers E env e).1)
          fun env e _ => (evalWithPowers_realDefinedAtZeroNaturalPowers E env e).1)⟩

/-- A variant with the same integral and the same result, and with at least the conditions of `r`. -/
theorem CalculusRule.NoCommonRealDomain.variant {hs : List HeadSemantics} {r r' : CalculusRule}
    (h : r.NoCommonRealDomain hs)
    (he : r'.x = r.x ∧ r'.body = r.body ∧ r'.result = r.result ∧ r'.integrals = r.integrals ∧
      r'.substs = r.substs) (hc : r.conditions ⊆ r'.conditions) : r'.NoCommonRealDomain hs := by
  obtain ⟨hx, hb, hr, hi, hs⟩ := he
  intro E hE
  simp only [ResultAndIntegrandsDefinedAt, hx, hb, hr, hi, hs]
  exact ⟨fun env h' => (h E hE).1 env fun c hm => h' c (hc hm),
    fun env h' => (h E hE).2 env fun c hm => h' c (hc hm)⟩

/-- From the rule without conditions and heads to every rule with the same integral and the same result. -/
theorem CalculusRule.NoCommonRealDomain.of_no_conditions {hs : List HeadSemantics} {r r' : CalculusRule}
    (h : r.NoCommonRealDomain []) (hr : r.conditions = [])
    (he : r'.x = r.x ∧ r'.body = r.body ∧ r'.result = r.result ∧ r'.integrals = r.integrals ∧
      r'.substs = r.substs) : r'.NoCommonRealDomain hs :=
  fun E _ => (h.variant he (by simp [hr])) E (by simp [HeadInterpretation.Admits])

end OSR.Calculus
