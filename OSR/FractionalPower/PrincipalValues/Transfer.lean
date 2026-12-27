module

public import OSR.FractionalPower.PrincipalValues.Laws

@[expose] public section

/-!
# The statement with principal values and the older one

`holdsWithPrincipalValues_of_holdsForAllExponents` and `holdsWithPrincipalValuesWithHeads_of_holdsForAllExponentsWithHeads`
derive the new statement from the older one if the integrand and the conditions have no root and no non-integer power of
a constant other than a positive integer (`CalculusRule.hasNoConstantBases`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The expressions of which a rule says that they are in their domain. -/
def _root_.OSR.Calculus.CalculusRule.claimedExpressions (r : CalculusRule) : List Expr :=
  r.result :: (r.integrals.map (·.2) ++ r.substs.map (·.2))

theorem mem_of_lookup_eq_some {h : String} {g : Expr} : ∀ {l : List (String × Expr)}, l.lookup h = some g → g ∈ l.map (·.2)
  | (k, e) :: l, hl => by
    rw [List.lookup_cons] at hl
    split at hl
    · simp [Option.some.inj hl]
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some hl)

/-- A statement stays true for a smaller domain of the integrand, fewer parameters, and a larger domain of the
expressions that it claims. -/
theorem holdsOnDomain_mono {r : CalculusRule} {D D' : (String → 𝕜) → Expr → Prop} {C C' : (String → 𝕜) → Condition → Prop}
    {F : Expr} (hF : ∀ env, D' env F → D env F) (hC : ∀ c ∈ r.conditions, ∀ env, C' env c → C env c)
    (hD : ∀ e ∈ r.claimedExpressions, ∀ env, D env e → D' env e) (h : r.HoldsOnDomain I P D C F) :
    r.HoldsOnDomain I P D' C' F := by
  have hG := hD _ (List.mem_cons_self ..)
  have hI : ∀ i ∈ r.integrals, ∀ env, D env i.2 → D' env i.2 := fun i hi =>
    hD _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
  have hS : ∀ {h g}, r.substs.lookup h = some g → ∀ env, D env g → D' env g := fun hl =>
    hD _ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_of_lookup_eq_some hl)))
  unfold CalculusRule.HoldsOnDomain at h ⊢
  cases hs : r.shape <;> simp only [hs] at h ⊢
  · intro env hc t ht
    exact (h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)).imp_left (hG _)
  · intro env ht
    exact (h env (ht.mono fun _ => hF _)).imp_left (hG _)
  · intro env hc t ht
    exact (h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)).imp_left fun h => h.mono fun _ => hG _
  · intro env hc t ht
    obtain ⟨h1, h2⟩ := h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)
    exact ⟨fun i hi => (h1 i hi).mono fun _ => hI i hi _, fun Φ hΦ => (h2 Φ hΦ).imp_left fun h => h.mono fun _ => hG _⟩
  · intro env hc t ht
    obtain ⟨h1, h2⟩ := h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)
    exact ⟨fun i hi => ⟨(h1 i hi).1.mono fun _ h g hg => hS hg _ (h g hg), (h1 i hi).2.mono fun _ => hI i hi _⟩,
      fun Φ hΦ => (h2 Φ hΦ).imp_left fun h => h.mono fun _ => hG _⟩
  · intro env hc t ht Φ hΦ
    obtain ⟨h1, h2, h3⟩ := h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _) Φ hΦ
    exact ⟨fun i hi => (h1 i hi).mono fun _ => hI i hi _, h2.mono fun _ => hG _, h3⟩

/-- `holdsOnDomain_mono` for a rule that leaves out branch cuts and points. -/
theorem holdsOnDomainOffBranchCuts_mono {r : CalculusRule} {D D' : (String → 𝕜) → Expr → Prop}
    {C C' : (String → 𝕜) → Condition → Prop} {es : List Expr} (hF : ∀ env, D' env r.body → D env r.body)
    (hcut : ∀ env, D env (undefinedOnBranchCutsOf r.body es) ↔ D' env (undefinedOnBranchCutsOf r.body es))
    (hzero : ∀ env, D' env (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body es) r.excluded) →
      D env (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body es) r.excluded))
    (hex : ∀ e ∈ r.excluded, ∀ env, D env e → D' env e)
    (hC : ∀ c ∈ r.conditions, ∀ env, C' env c → C env c)
    (hD : ∀ e ∈ r.claimedExpressions, ∀ env, D env e → D' env e) (h : r.HoldsOnDomainOffBranchCuts I P D C es) :
    r.HoldsOnDomainOffBranchCuts I P D' C' es := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hn env hc t ht => ?_, fun env hc t ht e he => ?_, holdsOnDomain_mono hzero hC hD h3⟩
  · exact (h1 hn env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)).mono fun _ h =>
      h.mono fun _ => (hcut _).1
  · exact (h2 env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => (hcut _).2) e he).mono fun _ =>
      And.imp_left (hex e he _)

theorem holdsForIntegrandWithPowers_iff {r : CalculusRule} {F : Expr} : r.HoldsForIntegrandWithPowers I P F ↔
    r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) F := by
  unfold CalculusRule.HoldsForIntegrandWithPowers CalculusRule.HoldsOnDomain
  cases r.shape <;> exact Iff.rfl

/-- The old statement has the shape of the new one: only the domains of expressions and conditions differ. -/
theorem holdsOffBranchCutsWithPowers_iff {r : CalculusRule} {es : List Expr} :
    r.HoldsOffBranchCutsWithPowers I P (BranchCutsAreThin I P) es ↔
      r.HoldsOnDomainOffBranchCuts I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) es := by
  have main : ∀ r' : CalculusRule, r'.HoldsAwayFromExcludedPointsWithPowers I P ↔
      (∀ env : String → 𝕜, (∀ c ∈ r'.conditions, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
        (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env r'.x v) r'.body) →
          ∀ e ∈ r'.excluded, ∀ᶠ v in 𝓝[≠] t, DefinedWithPowers I P (Function.update env r'.x v) e ∧
            evalWithPowers I P (Function.update env r'.x v) e ≠ 0) ∧
      r'.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) (undefinedAtZerosOf r'.body r'.excluded) := by
    intro r'
    unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers
    cases hx : r'.excluded with
    | nil => simp [undefinedAtZerosOf, holdsForIntegrandWithPowers_iff]
    | cons e es => simp only [holdsForIntegrandWithPowers_iff]; exact Iff.rfl
  cases es with
  | nil => exact (main r).trans (by simp [CalculusRule.HoldsOnDomainOffBranchCuts, undefinedOnBranchCutsOf])
  | cons e es =>
    exact (and_congr_right fun _ => main (r.awayFromBranchCuts (e :: es))).trans
      (and_congr_left fun _ => ⟨fun h _ => h, fun h => h (by simp)⟩)

/-- The integrand, what the rule leaves out, and the conditions have no root and no non-integer power of a
constant, except of a positive integer. -/
def _root_.OSR.Calculus.CalculusRule.hasNoConstantBases (r : CalculusRule) : Bool :=
  r.conditions.all Condition.hasNoConstantBases && r.body.hasNoConstantBases r.varyingVariables &&
    r.offCutComplex.all (fun e => e.hasNoConstantBases r.varyingVariables && e.variesWith r.varyingVariables) &&
    r.excluded.all (Expr.hasNoConstantBases r.varyingVariables)

/-- The same for the result and the residual integrals too. -/
def _root_.OSR.Calculus.CalculusRule.hasNoConstantBasesAnywhere (r : CalculusRule) : Bool :=
  r.hasNoConstantBases && r.claimedExpressions.all (Expr.hasNoConstantBases r.varyingVariables)

theorem hasNoConstantBases_undefinedOnBranchCutsOf {varying : List String} {F : Expr} (hF : F.hasNoConstantBases varying = true) :
    ∀ {es : List Expr}, (es.all fun e => e.hasNoConstantBases varying && e.variesWith varying) = true →
      (undefinedOnBranchCutsOf F es).hasNoConstantBases varying = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedOnBranchCutsOf, Expr.hasNoConstantBases, h.1, hasNoConstantBases_undefinedOnBranchCutsOf hF h.2]

theorem hasNoConstantBases_undefinedAtZerosOf {varying : List String} {F : Expr} (hF : F.hasNoConstantBases varying = true) :
    ∀ {es : List Expr}, es.all (Expr.hasNoConstantBases varying) = true →
      (undefinedAtZerosOf F es).hasNoConstantBases varying = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedAtZerosOf, Expr.hasNoConstantBases, h.1, hasNoConstantBases_undefinedAtZerosOf hF h.2]

theorem conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers {V : PrincipalDomain 𝕜} (L : PrincipalValueLaws I P V)
    {env : String → 𝕜} : ∀ {c : Condition}, c.hasNoConstantBases = true → ConditionHoldsWithPowers I P env c →
      ConditionHoldsWithPrincipalValues I P V env c
  | .or _ _, hb, h => by
    simp only [Condition.hasNoConstantBases, Bool.and_eq_true] at hb
    exact h.imp (conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers L hb.1)
      (conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers L hb.2)
  | .ne _ _, _, h | .gt _ _, _, h | .eq _ _, _, h | .ge _ _, _, h =>
    ⟨hasValueOffCuts_of_definedWithPowers L _ h.1, hasValueOffCuts_of_definedWithPowers L _ h.2.1, h.2.2⟩
  | .int _, _, h | .nint _, _, h | .rat _, _, h | .nrat _, _, h => ⟨hasValueOffCuts_of_definedWithPowers L _ h.1, h.2⟩
  | .defined _, _, h => hasValueOffCuts_of_definedWithPowers L _ h
  | .pred _ x b a, hb, h => by
    simp only [Condition.hasNoConstantBases, Bool.and_eq_true] at hb
    obtain ⟨h1, h2⟩ := evalBodiesOffCuts_eq_of_hasNoConstantBases L env hb.1
    simp only [ConditionHoldsWithPrincipalValues, h1, h2]
    exact ⟨(hasValueOffCuts_of_definedWithPowers_and L [] env a).2 h.1, h.2⟩

/-- **The new statement from the old one.** -/
theorem holdsWithPrincipalValuesWithHeads_of_holdsForAllExponentsWithHeads {r : CalculusRule} {hs : List HeadSemantics}
    (hb : r.hasNoConstantBases = true) (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    r.HoldsWithPrincipalValuesWithHeads hs .complex := by
  simp only [CalculusRule.hasNoConstantBases, Bool.and_eq_true, List.all_eq_true (p := Condition.hasNoConstantBases)] at hb
  obtain ⟨⟨⟨hC, hF⟩, hes⟩, hex⟩ := hb
  refine ⟨h.1, fun E hE => ?_⟩
  have L := PrincipalValueLaws.complexWithHeads E
  have hcut := hasNoConstantBases_undefinedOnBranchCutsOf hF hes
  exact holdsOnDomainOffBranchCuts_mono (fun _ => definedWithPowers_of_hasValueOffCuts L hF)
    (fun _ => ⟨hasValueOffCuts_of_definedWithPowers L _, definedWithPowers_of_hasValueOffCuts L hcut⟩)
    (fun _ => definedWithPowers_of_hasValueOffCuts L (hasNoConstantBases_undefinedAtZerosOf hcut hex))
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun c hm _ => conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues L (hC c hm))
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _) (holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE))

/-- **The old statement from the new one.**  So a refutation of the old one refutes the new one. -/
theorem holdsForAllExponentsWithHeads_of_holdsWithPrincipalValuesWithHeads {r : CalculusRule} {hs : List HeadSemantics}
    (hb : r.hasNoConstantBasesAnywhere = true) (h : r.HoldsWithPrincipalValuesWithHeads hs .complex) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  simp only [CalculusRule.hasNoConstantBasesAnywhere, CalculusRule.hasNoConstantBases, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hC, hF⟩, hes⟩, hex⟩, hG⟩ := hb
  refine ⟨h.1, fun E hE => holdsOffBranchCutsWithPowers_iff.2 ?_⟩
  have L := PrincipalValueLaws.complexWithHeads E
  have hcut := hasNoConstantBases_undefinedOnBranchCutsOf hF hes
  exact holdsOnDomainOffBranchCuts_mono (fun _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun _ => ⟨definedWithPowers_of_hasValueOffCuts L hcut, hasValueOffCuts_of_definedWithPowers L _⟩)
    (fun _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun e he _ => definedWithPowers_of_hasValueOffCuts L (List.all_eq_true.1 hex e he))
    (fun c hm _ => conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers L (List.all_eq_true.1 hC c hm))
    (fun e he _ => definedWithPowers_of_hasValueOffCuts L (List.all_eq_true.1 hG e he)) (h.2 E hE)

theorem holdsForAllExponents_complex_iff {r : CalculusRule} : r.HoldsForAllExponents .complex ↔
    r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (DefinedWithPowers _ PowerExtension.complex)
      (ConditionHoldsWithPowers _ PowerExtension.complex) r.body := by
  unfold CalculusRule.HoldsForAllExponents CalculusRule.HoldsOnDomain
  cases r.shape <;> exact Iff.rfl

theorem holdsWithPrincipalValues_of_holdsForAllExponents {r : CalculusRule} (hb : r.hasNoConstantBases = true)
    (h : r.HoldsForAllExponents .complex) : r.HoldsWithPrincipalValues .complex := by
  simp only [CalculusRule.hasNoConstantBases, Bool.and_eq_true, List.all_eq_true (p := Condition.hasNoConstantBases)] at hb
  have L := PrincipalValueLaws.complex
  exact holdsOnDomain_mono (fun _ => definedWithPowers_of_hasValueOffCuts L hb.1.1.2)
    (fun c hm _ => conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues L (hb.1.1.1 c hm))
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _) (holdsForAllExponents_complex_iff.1 h)

theorem holdsForAllExponents_of_holdsWithPrincipalValues {r : CalculusRule} (hb : r.hasNoConstantBasesAnywhere = true)
    (h : r.HoldsWithPrincipalValues .complex) : r.HoldsForAllExponents .complex := by
  simp only [CalculusRule.hasNoConstantBasesAnywhere, CalculusRule.hasNoConstantBases, Bool.and_eq_true] at hb
  have L := PrincipalValueLaws.complex
  exact holdsForAllExponents_complex_iff.2 (holdsOnDomain_mono (fun _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun c hm _ => conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers L (List.all_eq_true.1 hb.1.1.1.1 c hm))
    (fun e he _ => definedWithPowers_of_hasValueOffCuts L (List.all_eq_true.1 hb.2 e he)) h)

/-! ## In front of a proof

`.of_off_all_cuts (by decide)` turns a proof for constants off their cuts into one with principal values. -/

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.of_off_all_cuts {r : CalculusRule} {hs : List HeadSemantics}
    (hb : r.hasNoConstantBases = true) (h : r.HoldsForAllExponentsWithHeads hs .complex) : r.HoldsWithPrincipalValuesWithHeads hs .complex :=
  holdsWithPrincipalValuesWithHeads_of_holdsForAllExponentsWithHeads hb h

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues.of_off_all_cuts {r : CalculusRule}
    (hb : r.hasNoConstantBases = true) (h : r.HoldsForAllExponents .complex) : r.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_holdsForAllExponents hb h

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.not_of_off_all_cuts {r : CalculusRule} {hs : List HeadSemantics}
    (hb : r.hasNoConstantBasesAnywhere = true) (h : ¬r.HoldsForAllExponentsWithHeads hs .complex) :
    ¬r.HoldsWithPrincipalValuesWithHeads hs .complex :=
  mt (holdsForAllExponentsWithHeads_of_holdsWithPrincipalValuesWithHeads hb) h

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues.not_of_off_all_cuts {r : CalculusRule}
    (hb : r.hasNoConstantBasesAnywhere = true) (h : ¬r.HoldsForAllExponents .complex) : ¬r.HoldsWithPrincipalValues .complex :=
  mt (holdsForAllExponents_of_holdsWithPrincipalValues hb) h

/-- Over ℝ the two statements are the same. -/
theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.of_off_all_cuts_real {r : CalculusRule} {hs : List HeadSemantics}
    (h : r.HoldsForAllExponentsWithHeads hs .real) : r.HoldsWithPrincipalValuesWithHeads hs .real := h

/-- Over ℝ the two statements are the same. -/
theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues.of_off_all_cuts_real {r : CalculusRule}
    (h : r.HoldsForAllExponents .real) : r.HoldsWithPrincipalValues .real := h

/-- Over ℝ, back to the older statement, for the lemmas that take it. -/
theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.off_all_cuts_real {r : CalculusRule} {hs : List HeadSemantics}
    (h : r.HoldsWithPrincipalValuesWithHeads hs .real) : r.HoldsForAllExponentsWithHeads hs .real := h

/-- Over ℝ, back to the older statement, for the lemmas that take it. -/
theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues.off_all_cuts_real {r : CalculusRule}
    (h : r.HoldsWithPrincipalValues .real) : r.HoldsForAllExponents .real := h

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads.not_of_off_all_cuts_real {r : CalculusRule} {hs : List HeadSemantics}
    (h : ¬r.HoldsForAllExponentsWithHeads hs .real) : ¬r.HoldsWithPrincipalValuesWithHeads hs .real := h

theorem _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues.not_of_off_all_cuts_real {r : CalculusRule}
    (h : ¬r.HoldsForAllExponents .real) : ¬r.HoldsWithPrincipalValues .real := h

end OSR.FractionalPower
