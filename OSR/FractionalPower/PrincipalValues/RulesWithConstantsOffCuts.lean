module

public import OSR.FractionalPower.PrincipalValues.ConstantsOffCuts
public import OSR.FractionalPower.PrincipalValues.CoveredCuts

@[expose] public section

/-!
# The statement of a rule whose conditions keep its constants off their cuts

`holdsForAllExponentsWithHeads_of_constants_off_cut` takes the old theorem of the rule, its constant bases
(`CalculusRule.constantBases`), and a proof that they are off the cut or 0 wherever some of the conditions hold.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `holdsOnDomain_mono`, where the domain of the integrand only has to be smaller for parameters that satisfy the conditions. -/
theorem holdsOnDomain_mono_of_conditions {r : CalculusRule} {D D' : (String → 𝕜) → Expr → Prop} {C C' : (String → 𝕜) → Condition → Prop}
    {F : Expr} (hs : r.shape ≠ .limit)
    (hF : ∀ env, (∀ c ∈ r.conditions, C' env c) → ∀ v, D' (Function.update env r.x v) F → D (Function.update env r.x v) F)
    (hC : ∀ env, (∀ c ∈ r.conditions, C' env c) → ∀ c ∈ r.conditions, C env c)
    (hD : ∀ e ∈ r.claimedExpressions, ∀ env, D env e → D' env e) (h : r.HoldsOnDomain I P D C F) :
    r.HoldsOnDomain I P D' C' F := by
  have hG := hD _ (List.mem_cons_self ..)
  have hI : ∀ i ∈ r.integrals, ∀ env, D env i.2 → D' env i.2 := fun i hi =>
    hD _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
  have hS : ∀ {h g}, r.substs.lookup h = some g → ∀ env, D env g → D' env g := fun hl =>
    hD _ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_of_lookup_eq_some hl)))
  unfold CalculusRule.HoldsOnDomain at h ⊢
  cases hsh : r.shape <;> simp only [hsh] at h ⊢
  · intro env hc t ht
    exact (h env (hC env hc) t (ht.mono fun _ => hF env hc _)).imp_left (hG _)
  · exact absurd hsh hs
  · intro env hc t ht
    exact (h env (hC env hc) t (ht.mono fun _ => hF env hc _)).imp_left fun h => h.mono fun _ => hG _
  · intro env hc t ht
    obtain ⟨h1, h2⟩ := h env (hC env hc) t (ht.mono fun _ => hF env hc _)
    exact ⟨fun i hi => (h1 i hi).mono fun _ => hI i hi _, fun Φ hΦ => (h2 Φ hΦ).imp_left fun h => h.mono fun _ => hG _⟩
  · intro env hc t ht
    obtain ⟨h1, h2⟩ := h env (hC env hc) t (ht.mono fun _ => hF env hc _)
    exact ⟨fun i hi => ⟨(h1 i hi).1.mono fun _ h g hg => hS hg _ (h g hg), (h1 i hi).2.mono fun _ => hI i hi _⟩,
      fun Φ hΦ => (h2 Φ hΦ).imp_left fun h => h.mono fun _ => hG _⟩
  · intro env hc t ht Φ hΦ
    obtain ⟨h1, h2, h3⟩ := h env (hC env hc) t (ht.mono fun _ => hF env hc _) Φ hΦ
    exact ⟨fun i hi => (h1 i hi).mono fun _ => hI i hi _, h2.mono fun _ => hG _, h3⟩

end

deriving instance DecidableEq for OSR.Condition

/-- The rule is no limit and leaves out only cuts of varying expressions, its constant bases are in `L`, and `cs` are conditions of it;
`by decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.canKeepConstants (r : CalculusRule) (L : List Expr) (cs : List Condition) : Bool :=
  !decide (r.shape = .limit) && r.offCutComplex.all (Expr.variesWith r.varyingVariables) &&
    r.constantBases.all (Expr.isOneOf L) && cs.all fun c => r.conditions.any fun d => decide (d = c)

/-- Where the conditions `cs` hold, the constants `L` are off the cut or 0. -/
def ConditionsKeepConstants (cs : List Condition) (L : List Expr) : Prop :=
  ∀ E : HeadInterpretation ℂ, ∀ env : String → ℂ, (∀ c ∈ cs, ConditionHoldsWithPrincipalValues
    (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) → ∀ q ∈ L,
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env q ∈ Complex.slitPlane ∨
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env q = 0

section

variable {E : HeadInterpretation ℂ} {r : CalculusRule} {env : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem conditions_hold_of_conditionsKeepConstants (hoff : ConditionsKeepConstants r.conditions r.constantBases)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complex env c) : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c :=
  fun c hm => conditionHoldsWithPowers_of_constantBases (fun q hq => hoff E env hc q
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hm, hq⟩))) (hc c hm)

theorem definedWithPowers_of_conditionsKeepConstants (hoff : ConditionsKeepConstants r.conditions r.constantBases)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complex env c) {e : Expr}
    (he : ∀ q ∈ e.constantBases r.varyingVariables, q ∈ r.constantBases) (v : ℂ)
    (h : HasValueOffCuts J Q .complex r.varyingVariables (Function.update env r.x v) e) :
    DefinedWithPowers J Q (Function.update env r.x v) e :=
  (definedWithPowers_of_constantBases e fun q hq => by
    have hq' := variesWith_of_mem_constantBases e hq
    rw [eval_eq_of_not_mem E fun hm => by
      rw [Expr.variesWith, List.any_eq_false] at hq'
      exact hq' _ hm (by simp [CalculusRule.varyingVariables])]
    exact hoff E env hc q (he q hq)).1 h

theorem mem_constantBases_of_body {q : Expr} (hq : q ∈ r.body.constantBases r.varyingVariables) : q ∈ r.constantBases :=
  List.mem_append_right _ (List.mem_append_left _ hq)

end

theorem conditionsKeepConstants_of_canKeepConstants {r : CalculusRule} {L : List Expr} {cs : List Condition} (hr : r.canKeepConstants L cs = true)
    (hoff : ConditionsKeepConstants cs L) : ConditionsKeepConstants r.conditions r.constantBases := by
  simp only [CalculusRule.canKeepConstants, Bool.and_eq_true, List.all_eq_true] at hr
  refine fun E env hc q hq => hoff E env (fun c hm => hc c ?_) q (mem_of_isOneOf (hr.1.2 q hq))
  obtain ⟨d, hd, he⟩ := List.any_eq_true.1 (hr.2 c hm)
  exact of_decide_eq_true he ▸ hd

/-- **A rule with principal values whose conditions `cs` keep its constants `L` off their cuts.** -/
theorem holdsForAllExponentsWithHeads_of_constants_off_cut {r : CalculusRule} {hs : List HeadSemantics} (L : List Expr) (cs : List Condition)
    (h : r.HoldsOffAllCutsWithHeads hs .complex) (hr : r.canKeepConstants L cs = true) (hoff : ConditionsKeepConstants cs L) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  replace hoff := conditionsKeepConstants_of_canKeepConstants hr hoff
  simp only [CalculusRule.canKeepConstants, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at hr
  obtain ⟨⟨⟨hs, hv⟩, -⟩, -⟩ := hr
  refine ⟨h.1, fun E hE => ?_⟩
  have L := PrincipalValueLaws.complexWithHeads E
  obtain ⟨h1, h2, h3⟩ := holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)
  have b2 : ∀ q ∈ (undefinedOnBranchCutsOf r.body r.offCutComplex).constantBases r.varyingVariables, q ∈ r.constantBases := fun q hq =>
    match mem_constantBases_undefinedOnBranchCutsOf hq with
    | .inl h => mem_constantBases_of_body h
    | .inr (.inl h) => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
    | .inr (.inr ⟨e, he, h⟩) => by simp [hv e he] at h
  have b3 : ∀ q ∈ (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded).constantBases r.varyingVariables,
      q ∈ r.constantBases := fun q hq =>
    match mem_constantBases_undefinedAtZerosOf hq with
    | .inl h => b2 q h
    | .inr h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))
  refine ⟨fun hn env hc t ht => ?_, fun env hc t ht e he => ?_, holdsOnDomain_mono_of_conditions hs
    (fun env hc => definedWithPowers_of_conditionsKeepConstants hoff hc b3) (fun env => conditions_hold_of_conditionsKeepConstants hoff)
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _) h3⟩
  · exact (h1 hn env (conditions_hold_of_conditionsKeepConstants hoff hc) t (ht.mono fun _ =>
      definedWithPowers_of_conditionsKeepConstants hoff hc (fun _ => mem_constantBases_of_body) _)).mono fun _ h => h.mono fun _ =>
        hasValueOffCuts_of_definedWithPowers L _
  · exact (h2 env (conditions_hold_of_conditionsKeepConstants hoff hc) t (ht.mono fun _ =>
      definedWithPowers_of_conditionsKeepConstants hoff hc b2 _) e he).mono fun _ => And.imp_left (hasValueOffCuts_of_definedWithPowers L _)

/-- `holdsForAllExponentsWithHeads_of_constants_off_cut` for a rule without heads. -/
theorem holdsForAllExponents_of_constants_off_cut {r : CalculusRule} (L : List Expr) (cs : List Condition)
    (h : r.HoldsOffAllCuts .complex) (hr : r.canKeepConstants L cs = true) (hoff : ConditionsKeepConstants cs L) :
    r.HoldsForAllExponents .complex := by
  replace hoff := conditionsKeepConstants_of_canKeepConstants hr hoff
  simp only [CalculusRule.canKeepConstants, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr
  exact holdsOnDomain_mono_of_conditions hr.1.1.1
    (fun env hc => definedWithPowers_of_conditionsKeepConstants (E := FieldInterpretation.complex.ext) hoff hc fun _ => mem_constantBases_of_body)
    (fun env => conditions_hold_of_conditionsKeepConstants (E := FieldInterpretation.complex.ext) hoff)
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers PrincipalValueLaws.complex _) (holdsOffAllCuts_complex_iff.1 h)

/-- **A rule with principal values whose conditions keep the constants of its integrand off their cuts for a reason of its own**, which
`h` gives. The rule leaves out no cuts and no points, and its conditions have no constant on a cut. -/
theorem holdsForAllExponentsWithHeads_of_integrand_defined {r : CalculusRule} {hs : List HeadSemantics}
    (hr : (!decide (r.shape = .limit) && r.conditions.all Condition.hasNoConstantBases && r.offCutComplex.isEmpty && r.excluded.isEmpty) = true)
    (hF : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) →
      ∀ v, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex r.varyingVariables
          (Function.update env r.x v) r.body →
        DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) r.body)
    (h : r.HoldsOffAllCutsWithHeads hs .complex) : r.HoldsForAllExponentsWithHeads hs .complex := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.isEmpty_iff, List.all_eq_true] at hr
  obtain ⟨⟨⟨hs, hC⟩, hcut⟩, hex⟩ := hr
  refine ⟨h.1, fun E hE => ⟨fun hn => absurd hcut hn, fun _ _ _ _ e he => by simp [hex] at he, ?_⟩⟩
  have L := PrincipalValueLaws.complexWithHeads E
  have h3 := (holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)).2.2
  have hc : ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex env c) →
      ∀ c ∈ r.conditions, ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) env c := fun env hc c hm =>
    conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues L (hC c hm) (hc c hm)
  rw [hcut, hex] at h3 ⊢
  exact holdsOnDomain_mono_of_conditions hs (fun env h => hF E hE env (hc env h)) hc (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _) h3

end OSR.FractionalPower
