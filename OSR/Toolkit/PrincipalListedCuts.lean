module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.BranchCuts
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.PowersOfXOutOfSums

@[expose] public section

/-!
# Listed varying cuts with principal values of constants

The cuts of varying expressions can be controlled by their local
nonzero derivatives, without requiring fixed roots and powers inside
those expressions to avoid their own cuts. A stationary root may be
replaced by any of its legal principal values before testing where the
varying expression lands.
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

local notation "J" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" E => PowerExtension.complexWithHeads E

/-- Read the listed cuts of an expression when each cut varies with `x`. -/
theorem hasValueOffCuts_listed {E : HeadInterpretation ℂ} {ρ : String → ℂ} {F : Expr} {es : List Expr}
    (hv : ∀ e ∈ es, e.variesWith ["x"] = true)
    (h : HasValueOffCuts (J E) (Q E) .complex ["x"] ρ (undefinedOnBranchCutsOf F es)) :
    HasValueOffCuts (J E) (Q E) .complex ["x"] ρ F ∧
      ∀ e ∈ es, HasValueOffCuts (J E) (Q E) .complex ["x"] ρ e ∧
        evalWithPowers (J E) (Q E) ρ e ∈ Complex.slitPlane := by
  induction es with
  | nil => exact ⟨h, by simp⟩
  | cons e es ih =>
    have he := hv e (List.mem_cons_self ..)
    simp only [undefinedOnBranchCutsOf, HasValueOffCuts, he, true_and, Expr.closed, Bool.false_and,
      false_or, evalWithPowers] at h
    obtain ⟨hF, h'⟩ := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha)) h.1
    refine ⟨hF, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · have hp := h.2.2.2.resolve_left fun ⟨_, k, hk, _⟩ => two_inv_ne_int k (by
        simpa [one_div] using (intValue?_eq_some_iff _ _).1 hk)
      exact ⟨h.2.1, hp.resolve_right fun ⟨_, k, hk⟩ => two_inv_ne_int k (by simpa [one_div] using hk)⟩
    · exact h' a ha

/-- A finite list of varying analytic cut expressions leaves a dense open local domain. -/
theorem principal_cuts_of_varying {E : HeadInterpretation ℂ} (env : String → ℂ) {F : Expr}
    {es : List Expr} (h : ∀ t, (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F) →
      ∀ e ∈ es, (∀ᶠ v in 𝓝[≠] t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e) ∧
        HasNonzeroDerivativeNear t (fun v => evalWithPowers (J E) (Q E) (Function.update env "x" v) e)) :
    ∀ t, (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F ∧
        ∀ e ∈ es, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e ∧
          evalWithPowers (J E) (Q E) (Function.update env "x" v) e ∈ Complex.slitPlane := by
  induction es with
  | nil => exact fun t ht => (eventually_eventually_nhds.2 (ht.mono fun v hv => ⟨hv, by simp⟩)).frequently
  | cons e es ih =>
    intro t ht
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s, hsU, hs⟩ := frequently_nhds_iff.1 (ih (fun t hF a ha => h t hF a (List.mem_cons_of_mem _ ha)) t ht) U hU hUo
    obtain ⟨hd, f', hf⟩ := h s (hs.mono fun _ hv => hv.1) e List.mem_cons_self
    have h1 : ∀ᶠ p in 𝓝[≠] s, p ∈ U ∧ (∀ᶠ v in 𝓝 p, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) F ∧
        ∀ a ∈ es, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) a ∧
          evalWithPowers (J E) (Q E) (Function.update env "x" v) a ∈ Complex.slitPlane) ∧
        ∀ᶠ v in 𝓝 p, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e ∧
          HasDerivAt (fun v => evalWithPowers (J E) (Q E) (Function.update env "x" v) e) (f' v) v ∧ f' v ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hsU), nhdsWithin_le_nhds (eventually_eventually_nhds.2 hs),
        eventually_eventually_nhdsWithin.2 (hd.and hf), self_mem_nhdsWithin] with p h2 h3 h4 h5
      rw [isOpen_compl_singleton.nhdsWithin_eq h5] at h4
      exact ⟨h2, h3, h4⟩
    obtain ⟨p, hpU, hpF, hp⟩ := h1.exists
    obtain ⟨q, hq, hqU, hqF, hqd⟩ := (HasNonzeroDerivativeNear.frequently_slitPlane
      ⟨f', (hp.mono fun _ hv => hv.2).filter_mono nhdsWithin_le_nhds⟩ |>.and_eventually
        (Filter.Eventually.and (hUo.mem_nhds hpU) ((eventually_eventually_nhds.2 hpF).and (eventually_eventually_nhds.2 hp)))).exists
    refine ⟨q, hqU, ?_⟩
    filter_upwards [hq, hqF, hqd] with v h4 h5 h6
    exact ⟨h5.1, fun a ha => (List.mem_cons.1 ha).elim (fun eq => eq ▸ ⟨h6.1, h4⟩) (h5.2 a)⟩

/-- The principal-value analogue of `holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed`,
for an antiderivative whose listed cuts vary with `x`. -/
theorem principal_antiderivative_on_varying_cuts {hs : List HeadSemantics} {r : CalculusRule}
    (hr : r.shape = .antideriv ∧ r.x = "x" ∧ r.integrals = [] ∧ r.excluded = [])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hv : ∀ e ∈ r.offCutComplex, e.variesWith ["x"] = true)
    (hcut : ∀ E : HeadInterpretation ℂ, ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (J E) (Q E) .complex env c) → ∀ t,
      (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) r.body) →
      ∀ e ∈ r.offCutComplex,
        (∀ᶠ v in 𝓝[≠] t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e) ∧
        HasNonzeroDerivativeNear t (fun v => evalWithPowers (J E) (Q E) (Function.update env "x" v) e))
    (h : ∀ (E : HeadInterpretation ℂ) (env : String → ℂ),
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (J E) (Q E) .complex env c) → ∀ t,
      (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutComplex,
        HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) e ∧
        evalWithPowers (J E) (Q E) (Function.update env "x" v) e ∈ Complex.slitPlane) →
      (∀ᶠ v in 𝓝 t, HasValueOffCuts (J E) (Q E) .complex ["x"] (Function.update env "x" v) r.result) ∧
      HasDerivAt (fun v => evalWithPowers (J E) (Q E) (Function.update env "x" v) r.result)
        (evalWithPowers (J E) (Q E) (Function.update env "x" t) r.body) t) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  obtain ⟨hsh, hx, hIs, hex⟩ := hr
  have hVars : r.varyingVariables = ["x"] := by simp [CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, hx, hIs]
  refine ⟨hsup, fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, hVars, hx, hex, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    undefinedAtZerosOf, CalculusRule.HoldsOnDomain, hsh, evalWithPowers_undefinedOnBranchCutsOf]
  refine ⟨?_, ?_⟩
  · intro _ env hc t ht
    exact (principal_cuts_of_varying env (hcut E env hc) t ht).mono fun _ hs =>
      hs.mono fun _ hh => hasValueOffCuts_undefinedOnBranchCutsOf hh.1 hh.2
  · intro env hc t ht
    have hl := ht.mono fun _ hh => hasValueOffCuts_listed hv hh
    exact h E env hc t (hl.mono fun _ hh => hh.1) (hl.mono fun _ hh => hh.2)

end OSR.Toolkit
