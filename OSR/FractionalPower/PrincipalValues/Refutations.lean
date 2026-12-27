module

public import OSR.FractionalPower.PrincipalValues.ConstantsOffCuts
public import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts

@[expose] public section

/-!
# Refuting a rule at parameters that keep its constants off their cuts

A counterexample gives parameters and a point where the integrand has a value and the result has none, or another
derivative.  If the constant radicands of the rule are off the cut there (or 0), principal values change nothing: the
theorems here turn the statement with principal values into the older one for these parameters, and the counterexample
goes on from there.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The constant bases of the result, the new integrals, the integrand, and the conditions. -/
def _root_.OSR.Calculus.CalculusRule.allConstantBases (r : CalculusRule) : List Expr :=
  r.constantBases ++ r.claimedExpressions.flatMap (Expr.constantBases r.varyingVariables)

/-- For these parameters every constant base of the rule is off the cut or 0. -/
def _root_.OSR.Calculus.CalculusRule.ConstantsAreOffCuts (r : CalculusRule) (E : HeadInterpretation ℂ) (env : String → ℂ) : Prop :=
  ∀ q ∈ r.allConstantBases, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env q ∈
      Complex.slitPlane ∨
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env q = 0

section

variable {E : HeadInterpretation ℂ} {r : CalculusRule} {env : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem definedWithPowers_of_constantsAreOffCuts (hK : r.ConstantsAreOffCuts E env) {ρ : String → ℂ}
    (hρ : ∀ n, n ∉ r.varyingVariables → ρ n = env n) {e : Expr} (he : e ∈ r.claimedExpressions)
    (h : HasValueOffCuts J Q .complex r.varyingVariables ρ e) : DefinedWithPowers J Q ρ e :=
  (definedWithPowers_of_constantBases e fun q hq => by
    have hv := variesWith_of_mem_constantBases e hq
    have : evalWithPowers J Q ρ q = evalWithPowers J Q env q :=
      (evalWithPowers_and_definedWithPowers_congr J Q q fun n hn => hρ n fun hm => by
        simp only [Expr.variesWith, List.any_eq_false] at hv
        exact hv n hn (by simpa using hm)).1.1
    rw [this]
    exact hK q (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hq⟩))).1 h

theorem conditionHoldsWithPrincipalValues_of_constantBases {ρ : String → ℂ} : ∀ {c : Condition},
    (∀ q ∈ c.constantBases, evalWithPowers J Q ρ q ∈ Complex.slitPlane ∨ evalWithPowers J Q ρ q = 0) →
      ConditionHoldsWithPowers J Q ρ c → ConditionHoldsWithPrincipalValues J Q .complex ρ c
  | .or _ _, h, hc => hc.imp
      (conditionHoldsWithPrincipalValues_of_constantBases fun q hq => h q (List.mem_append_left _ hq))
      (conditionHoldsWithPrincipalValues_of_constantBases fun q hq => h q (List.mem_append_right _ hq))
  | .ne _ _, _, h | .gt _ _, _, h | .eq _ _, _, h | .ge _ _, _, h =>
    have L := PrincipalValueLaws.complexWithHeads E
    ⟨hasValueOffCuts_of_definedWithPowers L _ h.1, hasValueOffCuts_of_definedWithPowers L _ h.2.1, h.2.2⟩
  | .int _, _, h | .nint _, _, h | .rat _, _, h | .nrat _, _, h =>
    ⟨hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _ h.1, h.2⟩
  | .defined _, _, h => hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _ h
  | .pred _ x b a, h, hc => by
    have L := PrincipalValueLaws.complexWithHeads E
    have hb := evalBodiesOffCuts_eq (I := J) (P := Q) (V := .complex) (env := ρ) (env' := ρ) (x := x) (b := b) fun e he v =>
      ⟨rfl, (definedWithPowers_of_constantBases e fun q hq => by
          have hv := variesWith_of_mem_constantBases e hq
          have hn : ∀ n ∈ q.varList, Function.update ρ x v n = ρ n := fun n hn => Function.update_of_ne (fun hnx => by
            simp only [Expr.variesWith, List.any_eq_false] at hv
            exact hv n hn (by simp [hnx])) _ _
          rw [(evalWithPowers_and_definedWithPowers_congr J Q q hn).1.1]
          exact h q (List.mem_append_right _ (mem_constantBases_of_mem_elements he hq))).1,
        hasValueOffCuts_of_definedWithPowers L _⟩
    simp only [ConditionHoldsWithPrincipalValues, hb.1, hb.2]
    exact ⟨(hasValueOffCuts_of_definedWithPowers_and L [] ρ a).2 hc.1, hc.2⟩

theorem conditions_hold_with_principal_values (hK : r.ConstantsAreOffCuts E env)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) :
    ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complex env c := fun c hm =>
  conditionHoldsWithPrincipalValues_of_constantBases (fun q hq => hK q (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hm, hq⟩)))) (hc c hm)

private theorem update_eq (v : ℂ) (n : String) (hn : n ∉ r.varyingVariables) : Function.update env r.x v n = env n :=
  Function.update_of_ne (fun h => hn (by simp [CalculusRule.varyingVariables, h])) _ _

private theorem assignment_eq (Φ : String → ℂ → ℂ) (v : ℂ) (n : String) (hn : n ∉ r.varyingVariables) :
    assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v n = env n := by
  simp only [CalculusRule.varyingVariables, List.mem_cons, not_or] at hn
  change Function.update (fun n => if n ∈ r.integrals.map (·.1) then Φ n v else env n) r.x v n = _
  rw [Function.update_of_ne hn.1]
  exact ite_eq_right hn.2

/-- The older statement of a closed form, for these parameters. -/
theorem antiderivative_of_constants_off_cuts (hs : r.shape = .antideriv)
    (h : r.HoldsOnDomain J Q (HasValueOffCuts J Q .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complex) r.body)
    (hK : r.ConstantsAreOffCuts E env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.result) ∧
      HasDerivAt (fun v => evalWithPowers J Q (Function.update env r.x v) r.result) (evalWithPowers J Q (Function.update env r.x t) r.body) t := by
  unfold CalculusRule.HoldsOnDomain at h
  simp only [hs] at h
  exact (h env (conditions_hold_with_principal_values hK hc) t (hF.mono fun _ =>
    hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _)).imp_left fun h =>
      h.mono fun v => definedWithPowers_of_constantsAreOffCuts hK (update_eq v) (List.mem_cons_self ..)

/-- The older statement of a rule with new integrals, for these parameters and an integrand `F`. -/
theorem reduction_of_constants_off_cuts {F : Expr} (hs : r.shape = .antiderivRec)
    (h : r.HoldsOnDomain J Q (HasValueOffCuts J Q .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complex) F)
    (hK : r.ConstantsAreOffCuts E env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) F) :
    (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) i.2) ∧
      ∀ Φ : String → ℂ → ℂ, (∀ i ∈ r.integrals, HasDerivAt (Φ i.1) (evalWithPowers J Q (Function.update env r.x t) i.2) t) →
        (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
          HasDerivAt (fun v => evalWithPowers J Q (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
            (evalWithPowers J Q (Function.update env r.x t) F) t := by
  unfold CalculusRule.HoldsOnDomain at h
  simp only [hs] at h
  obtain ⟨h1, h2⟩ := h env (conditions_hold_with_principal_values hK hc) t (hF.mono fun _ =>
    hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _)
  exact ⟨fun i hi => (h1 i hi).mono fun v => definedWithPowers_of_constantsAreOffCuts hK (update_eq v)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))),
    fun Φ hΦ => (h2 Φ hΦ).imp_left fun h => h.mono fun v => definedWithPowers_of_constantsAreOffCuts hK (assignment_eq Φ v) (List.mem_cons_self ..)⟩

/-- The first claim of a rule with a substitution, in the older reading and for these parameters. -/
theorem substitution_of_constants_off_cuts (hs : r.shape = .antiderivSubst)
    (h : r.HoldsOnDomain J Q (HasValueOffCuts J Q .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complex) r.body)
    (hK : r.ConstantsAreOffCuts E env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals, (∀ᶠ v in 𝓝 t, ∀ g, r.substs.lookup i.1 = some g → DefinedWithPowers J Q (Function.update env r.x v) g) ∧
      ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers J Q env r.substs r.x i.1 t), DefinedWithPowers J Q (Function.update env r.x u) i.2 := by
  unfold CalculusRule.HoldsOnDomain at h
  simp only [hs] at h
  obtain ⟨h1, -⟩ := h env (conditions_hold_with_principal_values hK hc) t (hF.mono fun _ =>
    hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _)
  exact fun i hi => ⟨(h1 i hi).1.mono fun v hv g hg => definedWithPowers_of_constantsAreOffCuts hK (update_eq v)
      (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_of_lookup_eq_some hg))) (hv g hg),
    (h1 i hi).2.mono fun v => definedWithPowers_of_constantsAreOffCuts hK (update_eq v)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))⟩

end

/-! ## The same from the statement of a rule without cuts and excluded points -/

section

variable {r : CalculusRule} {hs : List HeadSemantics} {E : HeadInterpretation ℂ} {env : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem holdsOnDomain_body_of_holdsWithPrincipalValuesWithHeads (h : r.HoldsWithPrincipalValuesWithHeads hs .complex)
    (he : r.excluded = [] ∧ r.offCutComplex = []) (hE : E.Admits HeadSemantics.complex hs) :
    r.HoldsOnDomain J Q (HasValueOffCuts J Q .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complex) r.body := by
  have := (h.2 E hE).2.2
  rwa [he.1, he.2] at this

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.antiderivative_at (h : r.HoldsWithPrincipalValuesWithHeads hs .complex)
    (hr : r.shape = .antideriv ∧ r.excluded = [] ∧ r.offCutComplex = []) (hE : E.Admits HeadSemantics.complex hs) (env : String → ℂ)
    (hK : r.ConstantsAreOffCuts E env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.result) ∧
      HasDerivAt (fun v => evalWithPowers J Q (Function.update env r.x v) r.result) (evalWithPowers J Q (Function.update env r.x t) r.body) t :=
  antiderivative_of_constants_off_cuts hr.1 (holdsOnDomain_body_of_holdsWithPrincipalValuesWithHeads h hr.2 hE) hK hc t hF

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.reduction_at (h : r.HoldsWithPrincipalValuesWithHeads hs .complex)
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex = []) (hE : E.Admits HeadSemantics.complex hs) (env : String → ℂ)
    (hK : r.ConstantsAreOffCuts E env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) :
    (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) i.2) ∧
      ∀ Φ : String → ℂ → ℂ, (∀ i ∈ r.integrals, HasDerivAt (Φ i.1) (evalWithPowers J Q (Function.update env r.x t) i.2) t) →
        (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
          HasDerivAt (fun v => evalWithPowers J Q (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
            (evalWithPowers J Q (Function.update env r.x t) r.body) t :=
  reduction_of_constants_off_cuts hr.1 (holdsOnDomain_body_of_holdsWithPrincipalValuesWithHeads h hr.2 hE) hK hc t hF

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.substitution_at (h : r.HoldsWithPrincipalValuesWithHeads hs .complex)
    (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutComplex = []) (hE : E.Admits HeadSemantics.complex hs) (env : String → ℂ)
    (hK : r.ConstantsAreOffCuts E env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals, (∀ᶠ v in 𝓝 t, ∀ g, r.substs.lookup i.1 = some g → DefinedWithPowers J Q (Function.update env r.x v) g) ∧
      ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers J Q env r.substs r.x i.1 t), DefinedWithPowers J Q (Function.update env r.x u) i.2 :=
  substitution_of_constants_off_cuts hr.1 (holdsOnDomain_body_of_holdsWithPrincipalValuesWithHeads h hr.2 hE) hK hc t hF

end

section

variable {r : CalculusRule}

local notation "J" => FieldInterpretation.complex
local notation "Q" => PowerExtension.complex

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues.antiderivative_at (h : r.HoldsWithPrincipalValues .complex)
    (hr : r.shape = .antideriv) (env : String → ℂ)
    (hK : r.ConstantsAreOffCuts .none env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.result) ∧
      HasDerivAt (fun v => evalWithPowers J Q (Function.update env r.x v) r.result) (evalWithPowers J Q (Function.update env r.x t) r.body) t :=
  antiderivative_of_constants_off_cuts (E := .none) hr h hK hc t hF

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues.reduction_at (h : r.HoldsWithPrincipalValues .complex)
    (hr : r.shape = .antiderivRec) (env : String → ℂ)
    (hK : r.ConstantsAreOffCuts .none env) (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J Q env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) r.body) :
    (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (Function.update env r.x v) i.2) ∧
      ∀ Φ : String → ℂ → ℂ, (∀ i ∈ r.integrals, HasDerivAt (Φ i.1) (evalWithPowers J Q (Function.update env r.x t) i.2) t) →
        (∀ᶠ v in 𝓝 t, DefinedWithPowers J Q (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
          HasDerivAt (fun v => evalWithPowers J Q (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
            (evalWithPowers J Q (Function.update env r.x t) r.body) t :=
  reduction_of_constants_off_cuts (E := .none) hr h hK hc t hF

end

/-- `constants_off_cuts [rule, sample]` proves `rule.ConstantsAreOffCuts E sample` for a sample with numbers: it lists the constant
bases of the rule and computes them. -/
macro "constants_off_cuts" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [CalculusRule.ConstantsAreOffCuts, CalculusRule.allConstantBases, CalculusRule.constantBases, CalculusRule.claimedExpressions,
      Expr.constantBases, Condition.constantBases, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, Expr.isPositiveInteger, Expr.isIntegerTerm, $ls,*]
    try norm_num [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complex,
      PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.cpow_ofNat, Complex.div_re, Complex.div_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_succ, Complex.mul_re, Complex.mul_im, $ls,*]))

end OSR.FractionalPower
