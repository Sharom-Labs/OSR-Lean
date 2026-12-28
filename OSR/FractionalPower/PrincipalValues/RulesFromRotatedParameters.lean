module

public import OSR.FractionalPower.PrincipalValues.RotatedConditions
public import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.RotatedTransfer
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# The statement of a rule with principal values, from its old theorem

`holdsForAllExponentsWithHeads_of_rotated` takes the old theorem of the rule as it is.  The weights `ω` of the parameters say how
they are rotated; `by decide` checks that every sum has terms of one weight and that every constant base has a positive weight.  `ex` are
the variables of the exponents.  A rule with an inverse function of a constant is not covered, which the last argument checks by itself.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The weights with those of the holes in the result, which are the weights of the residual integrals. -/
def _root_.OSR.Calculus.CalculusRule.weightsWithHoles (r : CalculusRule) (ex : List String) (ω : List (String × Weight)) :
    List (String × Weight) :=
  r.integrals.map (fun i => (i.1, Weight.addMul ((i.2.weight? r.varyingVariables ex ((r.x, r.pointWeight ex ω i.1) :: ω)).getD []) 1
    (r.pointWeight ex ω i.1))) ++ ω

/-- The statement of the rule follows from the old one for rotated parameters; `by decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.canUseRotatedParameters (r : CalculusRule) (ex : List String) (ω : List (String × Weight)) : Bool :=
  match r.body.weight? r.varyingVariables ex ω with
  | some w => r.canBeRotated ex (r.weightsWithHoles ex ω) w r.restrictedBody
  | none => false

/-- Each cut has weight 0, so it is where the old statement has it; `by decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.cutsStay (r : CalculusRule) (ex : List String) (ω : List (String × Weight)) : Bool :=
  r.offCutComplex.isEmpty || match r.body.weight? r.varyingVariables ex ω with
    | some w => r.body.canBeRotated true r.conditions r.x r.residualIntegralHoles ex (r.weightsWithHoles ex ω) r.body.branchedParts w &&
        r.bodyOffCuts.canBeRotated false r.conditions r.x r.residualIntegralHoles ex (r.weightsWithHoles ex ω) r.body.branchedParts w
    | none => false

section

variable {E : HeadInterpretation ℂ} {ex : List String} {ω : List (String × Weight)}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- The cuts stay thin when their expressions have weight 0. -/
theorem cuts_are_thin_of_rotated {r : CalculusRule} {w wF : Weight} {F : Expr} (hr : r.canBeRotated ex ω wF F = true)
    (hF : r.body.canBeRotated true r.conditions r.x r.residualIntegralHoles ex ω r.body.branchedParts w = true)
    (hb : r.bodyOffCuts.canBeRotated false r.conditions r.x r.residualIntegralHoles ex ω r.body.branchedParts w = true)
    (h : ∀ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) →
        ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedWithPowers J Q (Function.update env r.x v) r.bodyOffCuts) (env : String → ℂ)
    (hC : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complexRoots env c) (t : ℂ)
    (hd : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots r.varyingVariables (Function.update env r.x v) r.body) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts J Q .complexRoots r.varyingVariables (Function.update env r.x v) r.bodyOffCuts := by
  simp only [CalculusRule.canBeRotated, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hex⟩, hc⟩, -⟩, -⟩, -⟩ := hr
  have hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ r.x ∧ s ∉ r.residualIntegralHoles := fun s hm => by
    simpa [not_or] using List.all_eq_true.1 hex s hm
  have hu : ChangesOnlyHoles env r.x r.residualIntegralHoles fun v => Function.update env r.x v := fun _ _ _ => rfl
  obtain ⟨δ, hC', hF', hG'⟩ := ((eventually_conditions_rotated hc hC).and
    ((eventually_rotated_eq hC hu (fun _ => rfl) hex hd hF).and
      (eventually_rotated_eq hC hu (fun h => absurd h (by simp)) hex hd hb))).exists
  simp only [rotateParameters_update (exponentialBase?_eq_none_of_canBeRotated hF _ (.head _))] at hF' hG'
  have hr := rotation_ne_zero δ ((weightOf ω r.x).val env)
  have h1 := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff hr).2
    (by filter_upwards [hd, hF'] with v h h' using h'.2.1 trivial h))
  have h2 : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedWithPowers J Q
      (Function.update (rotateParameters δ ω env env) r.x (v * rotation δ ((weightOf ω r.x).val env))) r.bodyOffCuts := by
    intro hn
    exact h1 ((eventually_nhds_mul_iff hr).2 (hn.mono fun s hs h => hs ((eventually_nhds_mul_iff hr).1 h)))
  exact (h2.and_eventually hG'.eventually_nhds).mono fun s hs => by
    filter_upwards [hs.1, hs.2] with v h h' using h'.2.2 h

end

/-- A rule with principal values from its old theorem, if its cuts are thin. -/
theorem holdsForAllExponentsWithHeads_of_rotated_of_thin {hs : List HeadSemantics} {r : CalculusRule} (ex : List String)
    (ω : List (String × Weight)) (h : r.HoldsOffAllCutsWithHeads hs .complex) (hr : r.canUseRotatedParameters ex ω = true)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → r.offCutComplex ≠ [] → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex
        r.varyingVariables (Function.update env r.x v) r.body) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex r.varyingVariables (Function.update env r.x v) r.bodyOffCuts)
    (hex : r.excluded = [] ∨ r.excluded = [.var r.x]) (hn : r.hasNoConstantArguments = true := by decide) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  unfold CalculusRule.canUseRotatedParameters at hr
  split at hr
  · obtain ⟨⟨nC, nF⟩, nes, nex⟩ := CalculusRule.hasNoConstantArguments_iff.1 hn
    refine ⟨h.1, fun E hE => ?_⟩
    obtain ⟨-, -, h3⟩ := holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)
    refine ⟨fun hne env hc t => hthin E hE hne env hc t, fun env _ t _ e he => ?_,
      holdsOnDomain_of_complexRoots nC (hasNoConstantArguments_undefinedAtZerosOf (hasNoConstantArguments_undefinedOnBranchCutsOf nF nes) nex)
        (holdsOnDomain_of_rotated hr (holdsForIntegrandWithPowers_iff.2 h3))⟩
    rw [hex.resolve_left (List.ne_nil_of_mem he)] at he
    obtain rfl := List.mem_singleton.1 he
    have h0 : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
      by_cases ht : t = 0
      · exact ht ▸ self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (eventually_ne_nhds ht)
    exact h0.mono fun v hv => ⟨trivial, by simpa only [evalWithPowers, Function.update_self] using hv⟩
  · cases hr

/-- **A rule with principal values from its old theorem.** -/
theorem holdsForAllExponentsWithHeads_of_rotated {hs : List HeadSemantics} {r : CalculusRule} (ex : List String)
    (ω : List (String × Weight)) (h : r.HoldsOffAllCutsWithHeads hs .complex) (hr : r.canUseRotatedParameters ex ω = true)
    (hthin : r.cutsStay ex ω = true ∨ ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditionsWithoutConstantBases r.partsWithoutConstantBases r.offCutComplex)
    (hex : r.excluded = [] ∨ r.excluded = [.var r.x]) (hn : r.hasNoConstantArguments = true := by decide) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine holdsForAllExponentsWithHeads_of_rotated_of_thin ex ω h hr (fun E hE hne env hc t => ?_) hex hn
  rcases hthin with hthin | hthin
  · unfold CalculusRule.canUseRotatedParameters at hr
    split at hr
    · rename_i w hw
      simp only [CalculusRule.cutsStay, hw, Bool.or_eq_true, List.isEmpty_iff, hne, false_or, Bool.and_eq_true] at hthin
      obtain ⟨⟨nC, nF⟩, -⟩ := CalculusRule.hasNoConstantArguments_iff.1 hn
      exact fun hd => (cuts_are_thin_of_rotated hr hthin.1 hthin.2 ((holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)).1 hne) env
        (fun c hm => (conditionHoldsWithPrincipalValues_complexRoots_iff (nC c hm)).2 (hc c hm)) t
        (hd.mono fun _ => (hasValueOffCuts_complexRoots_iff nF).2)).mono fun _ h => h.mono fun _ => hasValueOffCuts_of_complexRoots
    · cases hr
  · exact cuts_are_thin_of_parts (hthin E) env hc t

/-- The same for a rule without heads, cuts, and excluded points. -/
theorem holdsForAllExponents_of_rotated {r : CalculusRule} (ex : List String) (ω : List (String × Weight))
    (h : r.HoldsOffAllCuts .complex) (hr : (match r.body.weight? r.varyingVariables ex ω with
      | some w => r.canBeRotated ex (r.weightsWithHoles ex ω) w r.body
      | none => false) = true) (hn : r.hasNoConstantArguments = true := by decide) : r.HoldsForAllExponents .complex := by
  obtain ⟨⟨nC, nF⟩, -⟩ := CalculusRule.hasNoConstantArguments_iff.1 hn
  split at hr
  · exact holdsOnDomain_of_complexRoots (E := FieldInterpretation.complex.ext) nC nF (holdsOnDomain_of_rotated hr h)
  · cases hr

end OSR.FractionalPower
