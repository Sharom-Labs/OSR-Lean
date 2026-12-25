module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.SharedIntegrals

@[expose] public section

/-!
# Integration by parts with three integrals

Some of Rubi's rules integrate by parts a product `u A B` with two factors that are differentiated:
`∫ u A B = A B w + c₂ ∫ w A' B + c₃ ∫ w A B'` for `w = ∫ u`. Two integrands contain the first
integral.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The value and the domain of an expression whose integrals are all in `hs`. -/
theorem InterpretationLaws.val_assignmentWithIntegralValues_eq_update_of_hole_free (L : InterpretationLaws I P) {hs : List String} {e : Expr}
    (he : containsNoIntegral hs e = true) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    exprValue I P (assignmentWithIntegralValues env hs Φ "x" v) e = exprValue I P (Function.update env "x" v) e ∧
      (TermIsDefined I P (assignmentWithIntegralValues env hs Φ "x" v) e ↔ TermIsDefined I P (Function.update env "x" v) e) := by
  refine L.exprValue_congr_assignment e fun n hn => ?_
  have h' := List.all_eq_true.1 he n hn
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
  by_cases hx : n = "x"
  · subst hx
    simp [assignmentWithIntegralValues]
  · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, h', ite_false]

/-- The same for an expression that contains the first integral. -/
theorem InterpretationLaws.val_assignmentWithIntegralValues_cons_eq_update_of_hole_free (L : InterpretationLaws I P) {hs : List String} {e : Expr}
    (h1 : "I1" ∉ hs) (he : containsNoIntegral hs e = true) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜)
    (v : 𝕜) :
    exprValue I P (assignmentWithIntegralValues env ("I1" :: hs) Φ "x" v) e =
        exprValue I P (Function.update (Function.update env "x" v) "I1" (Φ "I1" v)) e ∧
      (TermIsDefined I P (assignmentWithIntegralValues env ("I1" :: hs) Φ "x" v) e ↔
        TermIsDefined I P (Function.update (Function.update env "x" v) "I1" (Φ "I1" v)) e) := by
  refine L.exprValue_congr_assignment e fun n hn => ?_
  have h' := List.all_eq_true.1 he n hn
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
  by_cases hi : n = "I1"
  · subst hi
    simp [assignmentWithIntegralValues]
  · by_cases hx : n = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp [assignmentWithIntegralValues, Function.update_of_ne hx, Function.update_of_ne hi, hi, h']

/-- **Integration by parts with three integrals.** The result is `V w + c₂ ∫ K₂ + c₃ ∫ K₃` with
`w = ∫ H`, where `K₂` and `K₃` contain `w`. Where the integrand is defined, `V H` must be the
integrand, and `V' y + c₂ K₂ + c₃ K₃ = 0` for every value `y` of `w`. -/
theorem InterpretationLaws.three_shared_integral_reduction_holds (L : InterpretationLaws I P) {cs : List Condition} {F V H K₂ K₃ T₂ T₃ : Expr} {c₂ c₃ : 𝕜}
    (hx : containsNoIntegral ["I1", "I2", "I3"] V = true ∧ containsNoIntegral ["I1", "I2", "I3"] H = true ∧
      containsNoIntegral ["I2", "I3"] K₂ = true ∧ containsNoIntegral ["I2", "I3"] K₃ = true)
    (hT₂ : ∀ ρ : String → 𝕜, exprValue I P ρ T₂ = c₂ * ρ "I2" ∧ TermIsDefined I P ρ T₂)
    (hT₃ : ∀ ρ : String → 𝕜, exprValue I P ρ T₃ = c₃ * ρ "I3" ∧ TermIsDefined I P ρ T₃)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) → ∀ y : 𝕜,
        (TermIsDefined I P (Function.update env "x" x) H ∧
          TermIsDefined I P (Function.update (Function.update env "x" x) "I1" y) K₂ ∧
          TermIsDefined I P (Function.update (Function.update env "x" x) "I1" y) K₃) ∧
        TermIsDefined I P (Function.update env "x" x) V ∧
        exprValue I P (Function.update env "x" x) V * exprValue I P (Function.update env "x" x) H =
          exprValue I P (Function.update env "x" x) F ∧
        ∃ d, HasDerivAt (fun v => exprValue I P (Function.update env "x" v) V) d x ∧
          d * y + c₂ * exprValue I P (Function.update (Function.update env "x" x) "I1" y) K₂ +
            c₃ * exprValue I P (Function.update (Function.update env "x" x) "I1" y) K₃ = 0) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs F
      (.app2 .add (.app2 .add (.app2 .mul V (.var "I1")) T₂) T₃)
      [("I1", H), ("I2", K₂), ("I3", K₃)] := by
  obtain ⟨fV, fH, f2, f3⟩ := hx
  intro env hc t hF Φ hΦ
  have hc' : ∀ cs : List Condition, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  have key := fun v h1 => h env (hc' cs hc) v h1 (Φ "I1" v)
  have rV := L.val_assignmentWithIntegralValues_eq_update_of_hole_free fV env Φ
  have rH := L.val_assignmentWithIntegralValues_eq_update_of_hole_free fH env Φ
  have r2 := L.val_assignmentWithIntegralValues_cons_eq_update_of_hole_free (by decide) f2 env Φ
  have r3 := L.val_assignmentWithIntegralValues_cons_eq_update_of_hole_free (by decide) f3 env Φ
  have h1 := hΦ ("I1", H) (by simp)
  have h2 := hΦ ("I2", K₂) (by simp)
  have h3 := hΦ ("I3", K₃) (by simp)
  simp only [List.map_cons, List.map_nil, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (rH t).1, (r2 t).1, (r3 t).1] at h1 h2 h3
  obtain ⟨-, -, e1, d, hd, e2⟩ := key t hF'
  simp only [List.map_cons, List.map_nil]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · filter_upwards [hF'.eventually_nhds] with v hv
    obtain ⟨k1, k2, k3⟩ := (key v hv).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((rH v).2.2 k1)
    · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((r2 v).2.2 k2)
    · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((r3 v).2.2 k3)
  · filter_upwards [hF'.eventually_nhds] with v hv
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ⟨⟨⟨(rV v).2.2 (key v hv).2.1, trivial⟩, (hT₂ _).2⟩, (hT₃ _).2⟩
  · have e : ∀ v, evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2", "I3"] Φ "x" v)
        (.app2 .add (.app2 .add (.app2 .mul V (.var "I1")) T₂) T₃) =
        exprValue I P (Function.update env "x" v) V * Φ "I1" v + c₂ * Φ "I2" v + c₃ * Φ "I3" v := by
      intro v
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      change exprValue I P _ V * assignmentWithIntegralValues env ["I1", "I2", "I3"] Φ "x" v "I1" + exprValue I P _ T₂ +
        exprValue I P _ T₃ = _
      rw [(rV v).1, (hT₂ _).1, (hT₃ _).1]
      simp [assignmentWithIntegralValues]
    simp only [e, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    refine (((hd.mul h1).add (h2.const_mul c₂)).add (h3.const_mul c₃)).congr_deriv ?_
    linear_combination e1 + e2

/-- If a rule by parts with three integrals holds, its second and third integrands are defined near
every point where the integrand is (as `exists_second_integrand_defined_of_shared_reduction`). -/
theorem exists_later_integrands_defined_of_three_shared {cs : List Condition} {F G H K J : Expr}
    (h : SharedIntegralReductionHoldsForAllExponents I P "x" cs F G [("I1", H), ("I2", K), ("I3", J)])
    (hx : containsNoIntegral ["I1", "I2", "I3"] H = true ∧ containsNoIntegral ["I2", "I3"] K = true ∧
      containsNoIntegral ["I2", "I3"] J = true) (env : String → 𝕜)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) :
    ∃ Φ : String → 𝕜 → 𝕜, ∀ᶠ v in 𝓝 t,
      DefinedWithPowers I P (assignmentWithIntegralValues env ["I1", "I2", "I3"] Φ "x" v) K ∧
        DefinedWithPowers I P (assignmentWithIntegralValues env ["I1", "I2", "I3"] Φ "x" v) J := by
  obtain ⟨hH, hK, hJ⟩ := hx
  have line : ∀ c : 𝕜, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id t).const_mul c
  let Ψ : String → 𝕜 → 𝕜 := fun _ v => evalWithPowers I P (Function.update env "x" t) H * v
  let k := evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2", "I3"] Ψ "x" t) K
  let j := evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2", "I3"] Ψ "x" t) J
  let Φ : String → 𝕜 → 𝕜 := fun n =>
    if n = "I2" then fun v => k * v else if n = "I3" then fun v => j * v else Ψ n
  have e : ∀ L : Expr, containsNoIntegral ["I2", "I3"] L = true →
      evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2", "I3"] Φ "x" t) L =
        evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2", "I3"] Ψ "x" t) L := by
    refine fun L hL => evalWithPowers_congr I P L fun n hn => ?_
    have h' := List.all_eq_true.1 hL n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp [assignmentWithIntegralValues, Function.update_of_ne hx, Φ, h'.1, h'.2]
  have key := (h env hc t hF Φ fun i hi => ?_).1
  · exact ⟨Φ, (key ("I2", K) (by simp)).and (key ("I3", J) (by simp))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · simp only [List.map_cons, List.map_nil, (evalWithPowers_assignmentWithIntegralValues_of_containsNoIntegral hH env Φ t).1]
    exact line _
  · simp only [List.map_cons, List.map_nil, e K hK]
    exact line k
  · simp only [List.map_cons, List.map_nil, e J hJ]
    exact line j

end OSR.Toolkit
