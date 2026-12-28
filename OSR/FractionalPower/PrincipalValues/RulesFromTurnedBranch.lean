module

public import OSR.FractionalPower.PrincipalValues.ThinCuts
public import OSR.FractionalPower.PrincipalValues.TurnedBranchTransfer

@[expose] public section

/-!
# The statement of a rule with principal values, from the turned branches

`holdsForAllExponentsWithHeads_of_turned` is `holdsOnDomain_of_turned` for the whole statement of a rule, with its branch cuts and
excluded points.  An old proof for every interpretation with `InterpretationLaws` proves its last hypothesis, with
`InterpretationLaws.turned`.

The inverse functions are not turned.  So a rule with one of a constant is not covered, which the last argument checks by itself.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The integrand where no listed expression is on a cut. -/
def _root_.OSR.Calculus.CalculusRule.bodyOffCuts (r : CalculusRule) : Expr := undefinedOnBranchCutsOf r.body r.offCutComplex

/-- The integrand where no listed expression is on a cut and no excluded expression is 0. -/
def _root_.OSR.Calculus.CalculusRule.restrictedBody (r : CalculusRule) : Expr := undefinedAtZerosOf r.bodyOffCuts r.excluded

/-- The whole statement of the rule can be read with the turned branch; `by decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.canUseTurnedBranch (r : CalculusRule) (ks : List Expr := []) : Bool :=
  r.canBeTurned r.restrictedBody ks &&
    (r.excluded.isEmpty || (r.canBeTurned r.bodyOffCuts &&
      r.excluded.all fun e => e.canBeTurned r.x r.residualIntegralHoles r.bodyOffCuts))

section

variable {E : HeadInterpretation ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- What the condition `a ∈ ℤ` says. -/
theorem exists_integer_of_int {a : Expr} {env : String → ℂ} (h : ConditionHoldsWithPrincipalValues J Q .complex env (.int a)) :
    ∃ k : ℤ, evalWithPowers J Q env a = k :=
  h.2.imp fun _ h => (intValue?_eq_some_iff _ _).1 h

theorem holdsOnDomainOffBranchCuts_of_turned {r : CalculusRule} {ks : List Expr} (hn : r.hasNoConstantArguments = true)
    (hr : r.canUseTurnedBranch ks = true)
    (hks : ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complex env c) →
      IntegersFollow E r.x r.residualIntegralHoles r.restrictedBody ks env)
    (hthin : r.offCutComplex ≠ [] →
      BranchCutsAreThin J Q r.x r.conditionsWithoutConstantBases r.partsWithoutConstantBases r.offCutComplex)
    (hex : r.excluded ≠ [] → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ExcludedPointsAreIsolatedForAllExponents _ (PowerExtension.turned E δ) r.x r.conditions r.bodyOffCuts r.excluded)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → r.HoldsForIntegrandWithPowers _ (PowerExtension.turned E δ) r.restrictedBody) :
    r.HoldsOnDomainOffBranchCuts J Q (HasValueOffCuts J Q .complex r.varyingVariables)
      (ConditionHoldsWithPrincipalValues J Q .complex) r.offCutComplex := by
  obtain ⟨hr, hx⟩ := Bool.and_eq_true_iff.1 hr
  obtain ⟨⟨nC, nF⟩, nes, nex⟩ := CalculusRule.hasNoConstantArguments_iff.1 hn
  have ncut := hasNoConstantArguments_undefinedOnBranchCutsOf nF nes
  refine ⟨fun hne env hc t => cuts_are_thin_of_parts (hthin hne) env hc t, fun env hc t hF e he => ?_,
    holdsOnDomain_of_complexRoots nC (hasNoConstantArguments_undefinedAtZerosOf ncut nex)
      (holdsOnDomain_of_turned hr (fun env hc => hks env fun c hm => (conditionHoldsWithPrincipalValues_complexRoots_iff (nC c hm)).1 (hc c hm)) h)⟩
  replace hc := fun c hm => (conditionHoldsWithPrincipalValues_complexRoots_iff (nC c hm)).2 (hc c hm)
  replace hF := hF.mono fun _ => (hasValueOffCuts_complexRoots_iff ncut).2
  have hne : r.excluded ≠ [] := List.ne_nil_of_mem he
  simp only [Bool.or_eq_true, List.isEmpty_iff, hne, false_or, Bool.and_eq_true] at hx
  obtain ⟨hb, hx⟩ := hx
  simp only [CalculusRule.canBeTurned, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨-, hcs⟩, hbF⟩, -⟩, -⟩ := hb
  have hu : ChangesOnlyHoles env r.x r.residualIntegralHoles fun v => Function.update env r.x v := fun _ _ _ => rfl
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with δ h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, ⟨h0, h1⟩, hC', hF', he'⟩ := (small.and ((eventually_conditions_turned hcs hc).and
    ((eventually_turned_eq hu hF integersFollow_nil hbF).and (eventually_turned_eq hu hF integersFollow_nil (List.all_eq_true.1 hx e he))))).exists
  have := hex hne δ h0 h1 env hC' t (by filter_upwards [hF, hF'] with v h h' using h'.2.2 h) e he
  filter_upwards [this, nhdsWithin_le_nhds he'] with v h h'
  exact ⟨hasValueOffCuts_of_complexRoots (h'.2.1 h.1), h'.1 ▸ h.2⟩

end

/-- `holdsForAllExponentsWithHeads_of_turned` for a rule whose conditions make the exponents `ks` of `x` integers, wherever those of `x` in the
integrand are: `n / 2`, say. -/
theorem holdsForAllExponentsWithHeads_of_turned_of_integers {hs : List HeadSemantics} {r : CalculusRule} (ks : List Expr) (hr : r.canUseTurnedBranch ks = true)
    (hks : ∀ E : HeadInterpretation ℂ, ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env c) → IntegersFollow E r.x r.residualIntegralHoles r.restrictedBody ks env)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : r.offCutComplex ≠ [] → ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditionsWithoutConstantBases r.partsWithoutConstantBases r.offCutComplex)
    (hex : r.excluded = [] ∨ r.excluded = [.var r.x])
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ δ : ℝ, 0 < δ → δ < 1 →
      r.HoldsForIntegrandWithPowers _ (PowerExtension.turned E δ) r.restrictedBody)
    (hn : r.hasNoConstantArguments = true := by decide) : r.HoldsForAllExponentsWithHeads hs .complex :=
  ⟨hsup, fun E hE => holdsOnDomainOffBranchCuts_of_turned hn hr (hks E) (fun hne => hthin hne E) (fun hne δ _ _ => by
    rw [hex.resolve_left hne]
    intro env _ t _ e he
    obtain rfl := List.mem_singleton.1 he
    have h0 : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
      by_cases ht : t = 0
      · exact ht ▸ self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (eventually_ne_nhds ht)
    exact h0.mono fun v hv => ⟨trivial, by simpa only [evalWithPowers, Function.update_self] using hv⟩) (h E hE)⟩

/-- **A rule with principal values from its proof for every branch.** -/
theorem holdsForAllExponentsWithHeads_of_turned {hs : List HeadSemantics} {r : CalculusRule} (hr : r.canUseTurnedBranch = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : r.offCutComplex ≠ [] → ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditionsWithoutConstantBases r.partsWithoutConstantBases r.offCutComplex)
    (hex : r.excluded = [] ∨ r.excluded = [.var r.x])
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ δ : ℝ, 0 < δ → δ < 1 →
      r.HoldsForIntegrandWithPowers _ (PowerExtension.turned E δ) r.restrictedBody)
    (hn : r.hasNoConstantArguments = true := by decide) : r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_of_turned_of_integers [] hr (fun _ _ _ => integersFollow_nil) hsup hthin hex h hn

/-- `holdsForAllExponentsWithHeads_of_turned_of_integers` for a rule without heads, cuts, and excluded points. -/
theorem holdsForAllExponents_of_turned_of_integers {r : CalculusRule} (ks : List Expr) (hr : r.canBeTurned r.body ks = true)
    (hks : ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation FieldInterpretation.complex.ext)
      (PowerExtension.complexWithHeads FieldInterpretation.complex.ext) .complex env c) →
        IntegersFollow FieldInterpretation.complex.ext r.x r.residualIntegralHoles r.body ks env)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 →
      r.HoldsForIntegrandWithPowers _ (PowerExtension.turned FieldInterpretation.complex.ext δ) r.body)
    (hn : r.hasNoConstantArguments = true := by decide) : r.HoldsForAllExponents .complex :=
  have ⟨⟨nC, nF⟩, _⟩ := CalculusRule.hasNoConstantArguments_iff.1 hn
  holdsOnDomain_of_complexRoots (E := FieldInterpretation.complex.ext) nC nF (holdsOnDomain_of_turned hr
    (fun env hc => hks env fun c hm => (conditionHoldsWithPrincipalValues_complexRoots_iff (nC c hm)).1 (hc c hm)) h)

/-- `holdsForAllExponentsWithHeads_of_turned` for a rule without heads, cuts, and excluded points. -/
theorem holdsForAllExponents_of_turned {r : CalculusRule} (hr : r.canBeTurned r.body = true)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 →
      r.HoldsForIntegrandWithPowers _ (PowerExtension.turned FieldInterpretation.complex.ext δ) r.body)
    (hn : r.hasNoConstantArguments = true := by decide) : r.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned_of_integers [] hr (fun _ _ => integersFollow_nil) h hn

end OSR.FractionalPower
