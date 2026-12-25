module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! # Substitution in a sum of integrals

Interpret designated residual integrals as functions and apply the ordinary chain rule
only to the terms with a substitution.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hasDerivAt_list_sum {ι : Type} {f : ι → 𝕜 → 𝕜} {f' : ι → 𝕜} {t : 𝕜} :
    ∀ l : List ι, (∀ i ∈ l, HasDerivAt (f i) (f' i) t) →
      HasDerivAt (fun v => (l.map fun i => f i v).sum) (l.map f').sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : 𝕜)
  | i :: l, h => by
    simpa using (h i (by simp)).fun_add (hasDerivAt_list_sum l fun j hj => h j (by simp [hj]))

private theorem InterpretationLaws.substitution_terms (L : InterpretationLaws I P) {x : String} {cs : List Condition} {F G : Expr}
    {ints subs : List (String × Expr)}
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F) → ∃ c y' : String → 𝕜,
        (∀ i ∈ ints, HasDerivAt (substitutedValueAtWithPowers I P env subs x i.1) (y' i.1) t ∧
          (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g → TermIsDefined I P (Function.update env x v) g) ∧
          ∀ᶠ w in 𝓝 (substitutedValueAtWithPowers I P env subs x i.1 t), TermIsDefined I P (Function.update env x w) i.2) ∧
        exprValue I P (Function.update env x t) F = (ints.map fun i =>
          c i.1 * (exprValue I P (Function.update env x (substitutedValueAtWithPowers I P env subs x i.1 t)) i.2 * y' i.1)).sum ∧
        ∀ᶠ v in 𝓝 t, ∀ Φ : String → 𝕜 → 𝕜,
          TermIsDefined I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G ∧
          exprValue I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G =
            (ints.map fun i => c i.1 * Φ i.1 (substitutedValueAtWithPowers I P env subs x i.1 v)).sum) :
    SubstitutionHoldsForAllExponents I P x cs F G ints subs := by
  intro env hc t hF
  obtain ⟨c, y', h1, h2, h3⟩ := h env (L.allConditionsHold_of_conditions hc) t (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
  refine ⟨fun i hi => ⟨(h1 i hi).2.1.mono fun v hv g hg => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv g hg),
    (h1 i hi).2.2.mono fun w hw => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hw⟩, fun Φ hΦ =>
    ⟨h3.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv Φ).1, ?_⟩⟩
  have h4 := hasDerivAt_list_sum (f := fun i v => c i.1 * Φ i.1 (substitutedValueAtWithPowers I P env subs x i.1 v))
    (f' := fun i => c i.1 * (exprValue I P (Function.update env x (substitutedValueAtWithPowers I P env subs x i.1 t)) i.2 * y' i.1))
    ints fun i hi => by
      have := ((hΦ i hi).comp t (h1 i hi).1).const_mul (c i.1)
      rwa [(L.evalWithPowers_eq_exprValue_and_defined_iff _ i.2).1] at this
  rw [← h2, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1] at h4
  exact h4.congr_of_eventuallyEq (h3.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (hv Φ).2)

private theorem InterpretationLaws.substitution_term [CharZero 𝕜] (L : InterpretationLaws I P) {g g' H H' : Expr}
    (h1 : symbolicDerivative "x" [] g = some g') (h2 : exponentsAreFreeOfVariable "x" g = true) (h3 : symbolicDerivative "x" [] H = some H')
    (h4 : exponentsAreFreeOfVariable "x" H = true) (env : String → 𝕜) (t : 𝕜)
    (d1 : TermIsDefined I P (Function.update env "x" t) g) (d2 : IsDifferentiableTerm I P "x" (Function.update env "x" t) g)
    (d3 : TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H)
    (d4 : IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H) :
    HasDerivAt (fun v => exprValue I P (Function.update env "x" v) g) (exprValue I P (Function.update env "x" t) g') t ∧
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) g) ∧
      ∀ᶠ w in 𝓝 (exprValue I P (Function.update env "x" t) g), TermIsDefined I P (Function.update env "x" w) H :=
  have h := L.hasDerivAt_exprValue_of_symbolicDerivative g' h1 h2 env t d1 d2
  ⟨h.1, h.2, (L.hasDerivAt_exprValue_of_symbolicDerivative H' h3 h4 env _ d3 d4).2⟩

/-- `∫ F dx = c₁ (∫ H₁ dy)[y = g(x)] + c₂ (∫ H₂ dy)[y = g(x)]`. -/
theorem InterpretationLaws.substitution_same_two [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition} {F G g g' H₁ H₁' H₂ H₂' : Expr}
    (hg : symbolicDerivative "x" [] g = some g') (hg' : exponentsAreFreeOfVariable "x" g = true)
    (h₁ : symbolicDerivative "x" [] H₁ = some H₁') (h₁' : exponentsAreFreeOfVariable "x" H₁ = true)
    (h₂ : symbolicDerivative "x" [] H₂ = some H₂') (h₂' : exponentsAreFreeOfVariable "x" H₂ = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) → ∃ c₁ c₂ : 𝕜,
        (TermIsDefined I P (Function.update env "x" t) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) g) ∧
        (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₁ ∧
          IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₁) ∧
        (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₂ ∧
          IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₂) ∧
        exprValue I P (Function.update env "x" t) F =
          c₁ * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₁ *
            exprValue I P (Function.update env "x" t) g') +
          c₂ * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₂ *
            exprValue I P (Function.update env "x" t) g') ∧
        ∀ v z₁ z₂ : 𝕜,
          TermIsDefined I P (Function.update (Function.update (Function.update env "I1" z₁) "I2" z₂) "x" v) G ∧
          exprValue I P (Function.update (Function.update (Function.update env "I1" z₁) "I2" z₂) "x" v) G =
            c₁ * z₁ + c₂ * z₂) :
    SubstitutionHoldsForAllExponents I P "x" cs F G [("I1", H₁), ("I2", H₂)] [("I1", g), ("I2", g)] := by
  refine L.substitution_terms fun env hc t hF => ?_
  obtain ⟨c₁, c₂, ⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩, hv, hG⟩ := h env hc t hF
  have e1 : ∀ v, substitutedValueAtWithPowers I P env [("I1", g), ("I2", g)] "x" "I1" v = exprValue I P (Function.update env "x" v) g :=
    fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ g).1
  have e2 : ∀ v, substitutedValueAtWithPowers I P env [("I1", g), ("I2", g)] "x" "I2" v = exprValue I P (Function.update env "x" v) g :=
    fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ g).1
  have T1 := L.substitution_term hg hg' h₁ h₁' env t d1 d2 d3 d4
  have T2 := L.substitution_term hg hg' h₂ h₂' env t d1 d2 d5 d6
  refine ⟨fun n => if n = "I1" then c₁ else c₂, fun _ => exprValue I P (Function.update env "x" t) g', ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [funext e1]; exact T1.1
    · exact T1.2.1.mono fun v hv g₁ hg₁ => Option.some.inj (show some g = some g₁ from hg₁) ▸ hv
    · rw [e1]; exact T1.2.2
    · rw [funext e2]; exact T2.1
    · exact T2.2.1.mono fun v hv g₁ hg₁ => Option.some.inj (show some g = some g₁ from hg₁) ▸ hv
    · rw [e2]; exact T2.2.2
  · simp [e1, e2, hv]
  · refine .of_forall fun v Φ => ?_
    have he : assignmentWithSubstitutedIntegralValuesWithPowers I P env ([("I1", H₁), ("I2", H₂)].map (·.1)) [("I1", g), ("I2", g)] Φ "x" v =
        Function.update (Function.update (Function.update env "I1" (Φ "I1" (exprValue I P (Function.update env "x" v) g)))
          "I2" (Φ "I2" (exprValue I P (Function.update env "x" v) g))) "x" v := by
      funext n
      by_cases hx : n = "x"
      · subst hx; simp [assignmentWithSubstitutedIntegralValuesWithPowers]
      by_cases h1 : n = "I1"
      · subst h1; simp [assignmentWithSubstitutedIntegralValuesWithPowers, e1]
      by_cases h2 : n = "I2"
      · subst h2; simp [assignmentWithSubstitutedIntegralValuesWithPowers, e2]
      simp [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne, hx, h1, h2]
    rw [he]
    simpa [e1, e2] using hG v _ _

/-- `∫ F dx = c₁ ∫ H₁ dx + c₂ ∫ H₂ dx + c₃ (∫ H₃ dy)[y = g(x)]`. -/
theorem InterpretationLaws.substitution_third [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition}
    {F G g g' H₁ H₁' H₂ H₂' H₃ H₃' : Expr}
    (hg : symbolicDerivative "x" [] g = some g') (hg' : exponentsAreFreeOfVariable "x" g = true)
    (h₁ : symbolicDerivative "x" [] H₁ = some H₁') (h₁' : exponentsAreFreeOfVariable "x" H₁ = true)
    (h₂ : symbolicDerivative "x" [] H₂ = some H₂') (h₂' : exponentsAreFreeOfVariable "x" H₂ = true)
    (h₃ : symbolicDerivative "x" [] H₃ = some H₃') (h₃' : exponentsAreFreeOfVariable "x" H₃ = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) → ∃ c₁ c₂ c₃ : 𝕜,
        (TermIsDefined I P (Function.update env "x" t) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) g) ∧
        (TermIsDefined I P (Function.update env "x" t) H₁ ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) H₁) ∧
        (TermIsDefined I P (Function.update env "x" t) H₂ ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) H₂) ∧
        (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₃ ∧
          IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₃) ∧
        exprValue I P (Function.update env "x" t) F =
          c₁ * exprValue I P (Function.update env "x" t) H₁ + c₂ * exprValue I P (Function.update env "x" t) H₂ +
          c₃ * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₃ *
            exprValue I P (Function.update env "x" t) g') ∧
        ∀ v z₁ z₂ z₃ : 𝕜,
          TermIsDefined I P (Function.update (Function.update (Function.update (Function.update env "I1" z₁) "I2" z₂) "I3" z₃) "x" v) G ∧
          exprValue I P (Function.update (Function.update (Function.update (Function.update env "I1" z₁) "I2" z₂) "I3" z₃) "x" v) G =
            c₁ * z₁ + c₂ * z₂ + c₃ * z₃) :
    SubstitutionHoldsForAllExponents I P "x" cs F G [("I1", H₁), ("I2", H₂), ("I3", H₃)] [("I3", g)] := by
  refine L.substitution_terms fun env hc t hF => ?_
  obtain ⟨c₁, c₂, c₃, ⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩, ⟨d7, d8⟩, hv, hG⟩ := h env hc t hF
  have e1 : ∀ v, substitutedValueAtWithPowers I P env [("I3", g)] "x" "I1" v = v := fun v => rfl
  have e2 : ∀ v, substitutedValueAtWithPowers I P env [("I3", g)] "x" "I2" v = v := fun v => rfl
  have e3 : ∀ v, substitutedValueAtWithPowers I P env [("I3", g)] "x" "I3" v = exprValue I P (Function.update env "x" v) g :=
    fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ g).1
  have T3 := L.substitution_term hg hg' h₃ h₃' env t d1 d2 d7 d8
  refine ⟨fun n => if n = "I1" then c₁ else if n = "I2" then c₂ else c₃,
    fun n => if n = "I3" then exprValue I P (Function.update env "x" t) g' else 1, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨hasDerivAt_id t, .of_forall fun v g₁ hg₁ => absurd (show none = some g₁ from hg₁) (by simp), (L.hasDerivAt_exprValue_of_symbolicDerivative H₁' h₁ h₁' env t d3 d4).2⟩,
      ⟨hasDerivAt_id t, .of_forall fun v g₁ hg₁ => absurd (show none = some g₁ from hg₁) (by simp), (L.hasDerivAt_exprValue_of_symbolicDerivative H₂' h₂ h₂' env t d5 d6).2⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [funext e3]; exact T3.1
    · exact T3.2.1.mono fun v hv g₁ hg₁ => Option.some.inj (show some g = some g₁ from hg₁) ▸ hv
    · rw [e3]; exact T3.2.2
  · simp [e1, e2, e3, hv, add_assoc]
  · refine .of_forall fun v Φ => ?_
    have he : assignmentWithSubstitutedIntegralValuesWithPowers I P env ([("I1", H₁), ("I2", H₂), ("I3", H₃)].map (·.1)) [("I3", g)] Φ "x" v =
        Function.update (Function.update (Function.update (Function.update env "I1" (Φ "I1" v)) "I2" (Φ "I2" v))
          "I3" (Φ "I3" (exprValue I P (Function.update env "x" v) g))) "x" v := by
      funext n
      by_cases hx : n = "x"
      · subst hx; simp [assignmentWithSubstitutedIntegralValuesWithPowers]
      by_cases h1 : n = "I1"
      · subst h1; simp [assignmentWithSubstitutedIntegralValuesWithPowers, e1]
      by_cases h2 : n = "I2"
      · subst h2; simp [assignmentWithSubstitutedIntegralValuesWithPowers, e2]
      by_cases h3 : n = "I3"
      · subst h3; simp [assignmentWithSubstitutedIntegralValuesWithPowers, e3]
      simp [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne, hx, h1, h2, h3]
    rw [he]
    simpa [e1, e2, e3, add_assoc] using hG v _ _ _

end OSR.Toolkit
