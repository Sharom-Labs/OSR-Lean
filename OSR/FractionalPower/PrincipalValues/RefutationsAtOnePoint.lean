module

public import OSR.FractionalPower.PrincipalValues.Refutations
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.PowersOfXOutOfSums

@[expose] public section

/-!
# Three ways to refute a rule with principal values at one point

Each theorem has the arguments of the one for the older statement, and one more: at the parameters of the sample the
constants of the rule are off their cuts (`CalculusRule.ConstantsAreOffCuts`, proved by `constants_off_cuts`).

* The result has no value: `not_holdsWithPrincipalValues_of_result_not_defined`.
* The new integrand or the new variable of a substitution has no value: `new_integrand_defined_at`, `new_variable_defined_at`.
* A reduction fails: `not_holdsWithPrincipalValuesWithHeads_of_not_reductionAt`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {r : CalculusRule} {hs : List HeadSemantics}

theorem not_holdsWithPrincipalValues_of_result_not_defined (hr : r.shape = .antideriv) {x : String} (hx : r.x = x) (env : String → ℂ)
    (hK : r.ConstantsAreOffCuts .none env) (t : ℂ)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none)
      (Function.update env x v) r.body)
    (hG : ¬DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) (Function.update env x t) r.result) :
    ¬r.HoldsWithPrincipalValues .complex := by
  subst hx
  exact fun h => hG (antiderivative_of_constants_off_cuts (E := .none) hr h hK hc t hF).1.self_of_nhds

section

variable {E : HeadInterpretation ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- The result has a value where the integrand does. -/
theorem result_defined_at (h : r.HoldsWithPrincipalValuesWithHeads hs .complex)
    (hr : r.shape = .antideriv ∧ r.excluded = [] ∧ r.offCutComplex = []) (hE : E.Admits HeadSemantics.complex hs) {x : String} (hx : r.x = x) (env : String → ℂ)
    (hK : r.ConstantsAreOffCuts E env) (t : ℂ) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env x v) r.body)
    (hG : ¬DefinedWithPowers J Q (Function.update env x t) r.result) : False := by
  subst hx
  exact hG (h.antiderivative_at hr hE env hK hc t hF).1.self_of_nhds

/-- The new integrand of a substitution has a value at the new variable. -/
theorem new_integrand_defined_at {n : String} {H g : Expr} (h : r.HoldsWithPrincipalValuesWithHeads hs .complex)
    (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutComplex = []) (hi : r.integrals = [(n, H)]) (hg : r.substs = [(n, g)])
    (hE : E.Admits HeadSemantics.complex hs) {x : String} (hx : r.x = x) (env : String → ℂ) (hK : r.ConstantsAreOffCuts E env) (t : ℂ)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env x v) r.body)
    (hH : ¬DefinedWithPowers J Q (Function.update env x (evalWithPowers J Q (Function.update env x t) g)) H) : False := by
  subst hx
  have h1 := (h.substitution_at hr hE env hK hc t hF (n, H) (by simp [hi])).2.self_of_nhds
  simp only [substitutedValueAtWithPowers, hg, List.lookup_cons, beq_self_eq_true] at h1
  exact hH h1

/-- The new variable of a substitution has a value. -/
theorem new_variable_defined_at {n : String} {H g : Expr} (h : r.HoldsWithPrincipalValuesWithHeads hs .complex)
    (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutComplex = []) (hi : r.integrals = [(n, H)]) (hg : r.substs = [(n, g)])
    (hE : E.Admits HeadSemantics.complex hs) {x : String} (hx : r.x = x) (env : String → ℂ) (hK : r.ConstantsAreOffCuts E env) (t : ℂ)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env x v) r.body)
    (hG : ¬DefinedWithPowers J Q (Function.update env x t) g) : False := by
  subst hx
  exact hG ((h.substitution_at hr hE env hK hc t hF (n, H) (by simp [hi])).1.self_of_nhds g (by simp [hg]))

end

/-- A complex rule off the negative real axis is refuted at a point off it. -/
theorem not_holdsWithPrincipalValuesWithHeads_of_not_reductionAt (hsh : r.shape = .antiderivRec) (hex : r.excluded = [])
    (hcut : r.offCutComplex = [.var r.x]) (env : String → ℂ) (hK : ∀ E, r.ConstantsAreOffCuts E env) {t : ℂ} (ht : t ∈ Complex.slitPlane)
    (h : ∀ E : HeadInterpretation ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env r.x v) r.body) ∧
      ¬ReductionAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.x r.body r.result r.integrals t) :
    ¬r.HoldsWithPrincipalValuesWithHeads hs .complex := by
  intro hr
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hr.1
  obtain ⟨h1, h2, h3⟩ := h E
  have h4 := (hr.2 E hE).2.2
  rw [hcut, hex] at h4
  have h5 := reduction_of_constants_off_cuts hsh h4 (hK E) h1 t (by
    filter_upwards [h2, Complex.isOpen_slitPlane.mem_nhds ht] with v h5 h6
    exact (definedWithPowers_undefinedOnBranchCutsOf_complex r.body _).2 ⟨h5, by simpa [DefinedWithPowers, evalWithPowers] using h6⟩)
  simp only [undefinedAtZerosOf, evalWithPowers_undefinedOnBranchCutsOf] at h5
  exact h3 h5

/-- A complex rule without heads and without cuts is refuted at one point, for one choice of its functions. -/
theorem not_holdsWithPrincipalValuesWithHeads_nil_of_not_reductionAt (E : HeadInterpretation ℂ) (hsh : r.shape = .antiderivRec) (hex : r.excluded = [])
    (hcut : r.offCutComplex = []) (env : String → ℂ) (hK : r.ConstantsAreOffCuts E env) {t : ℂ}
    (h1 : ∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (h2 : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) r.body)
    (h3 : ¬ReductionAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.x r.body r.result r.integrals t) :
    ¬r.HoldsWithPrincipalValuesWithHeads [] .complex := fun h =>
  h3 (h.reduction_at ⟨hsh, hex, hcut⟩ (by simp [HeadInterpretation.Admits]) env hK h1 t h2)

end OSR.FractionalPower
