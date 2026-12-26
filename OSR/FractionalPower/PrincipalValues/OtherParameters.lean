module

public import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rules from the same rule with other parameters

`holdsOnDomain_of_other_parameters`: for each choice of the parameters give another one, for which a rule with the same
integrand and result holds.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule with `f` applied to each of its expressions, and with the conditions `cs`. -/
def _root_.OSR.Calculus.CalculusRule.mapExpressions (r : CalculusRule) (f : Expr → Expr) (cs : List Condition) : CalculusRule :=
  { r with
    body := f r.body
    result := f r.result
    conditions := cs
    integrals := r.integrals.map fun i => (i.1, f i.2)
    substs := r.substs.map fun i => (i.1, f i.2)
    excluded := r.excluded.map f
    offCutReal := r.offCutReal.map f
    offCutComplex := r.offCutComplex.map f }

/-- `σ` is `env`, with other values for the variables that vary. -/
def AgreesOffVarying (varying : List String) (env σ : String → 𝕜) : Prop := ∀ n, n ∉ varying → σ n = env n

/-- **Other parameters.**  For each assignment `env` that satisfies the conditions, let `env'` satisfy the conditions
of the rule `r.mapExpressions f cs`, such that the integrand, the result, and the residual integrals have the same
values.  Then the statement for that rule gives the statement for `r`. -/
theorem holdsOnDomain_of_other_parameters {r : CalculusRule} {f : Expr → Expr} {cs : List Condition}
    {D D' : (String → 𝕜) → Expr → Prop} {C C' : (String → 𝕜) → Condition → Prop} (hlimit : r.shape ≠ .limit)
    (hderiv : r.shape ≠ .deriv) (hsubst : r.shape ≠ .antiderivSubst)
    (h : ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C' env c) → ∃ env' : String → 𝕜, (∀ c ∈ cs, C env' c) ∧
      (∀ n ∈ r.varyingVariables, env' n = env n) ∧
      ∀ σ σ' : String → 𝕜, AgreesOffVarying r.varyingVariables env σ → AgreesOffVarying r.varyingVariables env' σ' →
        (∀ n ∈ r.varyingVariables, σ' n = σ n) →
        (D' σ r.body → D σ' (f r.body)) ∧ evalWithPowers I P σ' (f r.body) = evalWithPowers I P σ r.body ∧
        ∀ e ∈ r.claimedExpressions, (D σ' (f e) → D' σ e) ∧ evalWithPowers I P σ' (f e) = evalWithPowers I P σ e)
    (hr : (r.mapExpressions f cs).HoldsOnDomain I P D C (f r.body)) : r.HoldsOnDomain I P D' C' r.body := by
  have hx : r.x ∈ r.varyingVariables := List.mem_cons_self
  have hholes : ∀ n ∈ r.integrals.map (·.1), n ∈ r.varyingVariables := fun n hn => List.mem_cons_of_mem _ hn
  have up : ∀ (env : String → 𝕜) (v : 𝕜), AgreesOffVarying r.varyingVariables env (Function.update env r.x v) :=
    fun env v n hn => Function.update_of_ne (fun e => hn (by rw [e]; exact hx)) _ _
  have upΦ : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜), AgreesOffVarying r.varyingVariables env
      (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) := fun env Φ v n hn => by
    have e : n ≠ r.x := fun e => hn (by rw [e]; exact hx)
    rw [assignmentWithIntegralValues, Function.update_of_ne e, ite_eq_right fun h => hn (hholes n h)]
  have hG : r.result ∈ r.claimedExpressions := List.mem_cons_self
  have hI : ∀ i ∈ r.integrals, i.2 ∈ r.claimedExpressions := fun i hi =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  have hn : (r.integrals.map fun i => (i.1, f i.2)).map (·.1) = r.integrals.map (·.1) := by simp
  unfold CalculusRule.HoldsOnDomain at hr ⊢
  simp only [CalculusRule.mapExpressions, hn, List.forall_mem_map] at hr
  cases hs : r.shape <;> simp only [hs] at hr ⊢ <;>
    try first | exact absurd hs hlimit | exact absurd hs hderiv | exact absurd hs hsubst
  all_goals
    intro env hc t ht
    obtain ⟨env', hc', henv, hv⟩ := h env hc
    have hu : ∀ v, _ := fun v => hv _ _ (up env v) (up env' v) fun n hn => by
      by_cases e : n = r.x
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e, henv n hn]
    have huΦ : ∀ (Φ : String → 𝕜 → 𝕜) (v), _ := fun Φ v => hv _ _ (upΦ env Φ v) (upΦ env' Φ v) fun n hn => by
      unfold assignmentWithIntegralValues
      by_cases e : n = r.x
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e, henv n hn]
    have hr := hr env' hc' t (ht.mono fun v => (hu v).1)
  · rw [(hu t).2.1] at hr
    simp only [((hu _).2.2 _ hG).2] at hr
    exact ⟨hr.1.mono fun v => ((hu v).2.2 _ hG).1, hr.2⟩
  · refine ⟨fun i hi => (hr.1 i hi).mono fun v => ((hu v).2.2 _ (hI i hi)).1, fun Φ hΦ => ?_⟩
    have h2 := hr.2 Φ fun i hi => by rw [((hu t).2.2 _ (hI i hi)).2]; exact hΦ i hi
    rw [(hu t).2.1] at h2
    simp only [((huΦ Φ _).2.2 _ hG).2] at h2
    exact ⟨h2.1.mono fun v => ((huΦ Φ v).2.2 _ hG).1, h2.2⟩
  · intro Φ hΦ
    have h2 := hr Φ fun i hi => by rw [((huΦ Φ t).2.2 _ (hI i hi)).2]; exact hΦ i hi
    rw [(hu t).2.1] at h2
    simp only [((huΦ Φ _).2.2 _ hG).2] at h2
    exact ⟨fun i hi => (h2.1 i hi).mono fun v => ((huΦ Φ v).2.2 _ (hI i hi)).1,
      h2.2.1.mono fun v => ((huΦ Φ v).2.2 _ hG).1, h2.2.2⟩

end OSR.FractionalPower
