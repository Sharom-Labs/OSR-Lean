module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Integration by parts with an integral in the next integrand

Some of Rubi's rules set `u = ∫ A B dx` and return
`∫ U ^ m A B dx = U ^ m u - k m ∫ U ^ (m - 1) u dx` for a linear `U` with derivative `k`.  The
second integrand contains the first integral.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The value and the domain of an expression without integrals. -/
theorem evalWithPowers_assignmentWithIntegralValues_of_containsNoIntegral {holes : List String} {e : Expr} (he : containsNoIntegral holes e = true)
    (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    evalWithPowers I P (assignmentWithIntegralValues env holes Φ "x" v) e = evalWithPowers I P (Function.update env "x" v) e ∧
      (DefinedWithPowers I P (assignmentWithIntegralValues env holes Φ "x" v) e ↔
        DefinedWithPowers I P (Function.update env "x" v) e) := by
  have h : ∀ n ∈ e.varList, assignmentWithIntegralValues env holes Φ "x" v n = Function.update env "x" v n := by
    intro n hn
    have h' := List.all_eq_true.1 he n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, h', ite_false]
  exact ⟨evalWithPowers_congr I P e h, definedWithPowers_congr I P e h⟩

/-- `∫ U ^ m A B = U ^ m u + T` with `u = ∫ A B` and `T = -k m ∫ U ^ (m - 1) u`. -/
theorem shared_integral_reduction_holds_by_parts (K : PowerDerivativeLaws I P) {cs : List Condition} {U A B T : Expr}
    (k : (String → 𝕜) → 𝕜)
    (hU : containsNoIntegral ["I1", "I2"] U = true) (hA : containsNoIntegral ["I1", "I2"] A = true)
    (hB : containsNoIntegral ["I1", "I2"] B = true)
    (dU : ∀ (env : String → 𝕜) (t : 𝕜),
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) U) (k env) t)
    (hT : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜),
      evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) T = -(k env * env "m") * Φ "I2" v ∧
        DefinedWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) T) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs (.app2 .mul (.app2 .mul (.pow U (.var "m")) A) B)
      (.app2 .add (.app2 .mul (.pow U (.var "m")) (.var "I1")) T)
      [("I1", .app2 .mul A B),
        ("I2", .app2 .mul (.pow U (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))
          (.var "I1"))] := by
  intro env _ t hF Φ hΦ
  have h1 := hΦ ("I1", _) (List.mem_cons_self ..)
  have h2 := hΦ ("I2", _) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  have em : ∀ v, assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v "m" = env "m" := fun v => by simp [assignmentWithIntegralValues]
  have e1 : ∀ v, assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v "I1" = Φ "I1" v := fun v => by simp [assignmentWithIntegralValues]
  have em' : ∀ v, Function.update env "x" v "m" = env "m" := fun v => by simp
  have rU := fun v => evalWithPowers_assignmentWithIntegralValues_of_containsNoIntegral (I := I) (P := P) hU env Φ v
  have rA := fun v => evalWithPowers_assignmentWithIntegralValues_of_containsNoIntegral (I := I) (P := P) hA env Φ v
  have rB := fun v => evalWithPowers_assignmentWithIntegralValues_of_containsNoIntegral (I := I) (P := P) hB env Φ v
  have en : (env "m" + ((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [List.map_cons, List.map_nil, evalWithPowers, Expr.closed, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false, em, e1, (rU _).1, (rA _).1, (rB _).1, en] at h1 h2
  simp only [DefinedWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, evalWithPowers,
    em'] at hF
  simp only [List.map_cons, List.map_nil]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 hi with rfl | hi
    · filter_upwards [hF] with v hv
      simp only [DefinedWithPowers]
      exact ⟨(rA v).2.2 hv.1.2, (rB v).2.2 hv.2⟩
    · rw [List.mem_singleton.1 hi]
      filter_upwards [hF] with v hv
      simp only [DefinedWithPowers, Expr.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        false_and, false_or, true_and, and_true, evalWithPowers, em, (rU v).1, en]
      exact ⟨(rU v).2.2 hv.1.1.1, K.shift_defined _ _ (-1) hv.1.1.2⟩
  · filter_upwards [hF] with v hv
    simp only [DefinedWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and,
      and_true, evalWithPowers, em, (rU v).1]
    exact ⟨⟨(rU v).2.2 hv.1.1.1, hv.1.1.2⟩, (hT env Φ v).2⟩
  · have hd := hF.self_of_nhds.1.1.2
    have h3 := ((K.deriv _ _ hd).comp t (dU env t)).mul h1
    have h4 := h3.add (h2.const_mul (-(k env * env "m")))
    simp only [evalWithPowers, Expr.closed, Bool.false_eq_true, ite_false, em, e1, (rU _).1, em',
      (hT env Φ _).1]
    refine h4.congr_deriv ?_
    have es : env "m" + ((-1 : ℤ) : 𝕜) = env "m" - 1 := by
      push_cast
      ring
    rw [es]
    simp only [Function.comp_def]
    ring

/-- The derivative of a linear function. -/
theorem hasDerivAt_evalWithPowers_c_add_d_mul_x (env : String → 𝕜) (t : 𝕜) :
    HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v)
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (env "d") t := by
  simpa [evalWithPowers] using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")

/-- The derivative of a multiple of the variable. -/
theorem hasDerivAt_evalWithPowers_f_mul_x (env : String → 𝕜) (t : 𝕜) :
    HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v)
      (.app2 .mul (.var "f") (.var "x"))) (env "f") t := by
  simpa [evalWithPowers] using (hasDerivAt_id t).const_mul (env "f")

/-- The second term of Rubi's result, with its two spellings. -/
theorem evalWithPowers_neg_mul_last_integral (n : String) (hn : n ≠ "x" ∧ n ≠ "I1" ∧ n ≠ "I2") (env : String → 𝕜)
    (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    (evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var n)) (.var "m")) (.var "I2")) =
          -(env n * env "m") * Φ "I2" v ∧
      DefinedWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var n)) (.var "m")) (.var "I2"))) ∧
    (evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var n) (.var "m")) (.var "I2"))) =
          -(env n * env "m") * Φ "I2" v ∧
      DefinedWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v)
        (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var n) (.var "m")) (.var "I2")))) := by
  obtain ⟨h1, h2, h3⟩ := hn
  simp only [evalWithPowers, DefinedWithPowers, assignmentWithIntegralValues, Function.update_of_ne h1, List.mem_cons, h2, h3,
    List.not_mem_nil, or_false, ite_false]
  simp

/-- `shared_integral_reduction_holds`, where `T` is any term that is differentiated as a multiple of `∫ K`.  The result is
`V u + T` with `u = ∫ H`, and `K` contains `u`. -/
theorem InterpretationLaws.shared_integral_reduction_holds_of_linear_term [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition}
    {F V V' H K T R : Expr}
    (hR : R = .app2 .add (.app2 .mul V (.var "I1")) T ∨
      R = .app2 .add (.app2 .mul (.var "I1") V) T)
    (hV : symbolicDerivative "x" [] V = some V')
    (hx : exponentsAreFreeOfVariable "x" V = true ∧
      containsNoIntegral ["I1", "I2"] V = true ∧ containsNoIntegral ["I1", "I2"] H = true ∧
        containsNoIntegral ["I2"] K = true ∧ containsNoIntegral ["I1"] T = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) → ∀ y z : 𝕜,
        z = exprValue I P (Function.update (Function.update env "x" x) "I1" y) K →
        (TermIsDefined I P (Function.update env "x" x) H ∧
          TermIsDefined I P (Function.update (Function.update env "x" x) "I1" y) K) ∧
        (TermIsDefined I P (Function.update env "x" x) V ∧ IsDifferentiableTerm I P "x" (Function.update env "x" x) V) ∧
        exprValue I P (Function.update env "x" x) V * exprValue I P (Function.update env "x" x) H =
          exprValue I P (Function.update env "x" x) F ∧
        ∃ w, exprValue I P (Function.update env "x" x) V' * y + w = 0 ∧
          ∀ Φ : String → 𝕜 → 𝕜, HasDerivAt (Φ "I2") z x →
            HasDerivAt (fun v => exprValue I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) T) w x ∧
              ∀ᶠ v in 𝓝 x, TermIsDefined I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) T) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs F R [("I1", H), ("I2", K)] := by
  obtain ⟨xV, fV, fH, fK, fT⟩ := hx
  intro env hc t hF Φ hΦ
  have hc' : ∀ cs : List Condition, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  have key := fun v h1 h2 => h env (hc' cs hc) v h1 h2 (Φ "I1" v) _ rfl
  have near : ∀ {e : Expr}, containsNoIntegral ["I1", "I2"] e = true → ∀ v,
      exprValue I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) e = exprValue I P (Function.update env "x" v) e ∧
        (TermIsDefined I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) e ↔ TermIsDefined I P (Function.update env "x" v) e) := by
    intro e he v
    refine L.exprValue_congr_assignment e fun n hn => ?_
    have h' := List.all_eq_true.1 he n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, h', ite_false]
  have rK : ∀ v, exprValue I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) K =
        exprValue I P (Function.update (Function.update env "x" v) "I1" (Φ "I1" v)) K ∧
      (TermIsDefined I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) K ↔
        TermIsDefined I P (Function.update (Function.update env "x" v) "I1" (Φ "I1" v)) K) := by
    intro v
    refine L.exprValue_congr_assignment K fun n hn => ?_
    have h' := List.all_eq_true.1 fK n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_singleton] at h'
    by_cases h1 : n = "I1"
    · subst h1
      simp [assignmentWithIntegralValues]
    · by_cases hx : n = "x"
      · subst hx
        simp [assignmentWithIntegralValues]
      · simp [assignmentWithIntegralValues, Function.update_of_ne hx, Function.update_of_ne h1, h1, h']
  have rT : ∀ v, exprValue I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) T =
        exprValue I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) T ∧
      (TermIsDefined I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) T ↔ TermIsDefined I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) T) := by
    intro v
    refine L.exprValue_congr_assignment T fun n hn => ?_
    have h' := List.all_eq_true.1 fT n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_singleton] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp [assignmentWithIntegralValues, Function.update_of_ne hx, h']
  have r1 : ∀ v, assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v "I1" = Φ "I1" v := fun v => by simp [assignmentWithIntegralValues]
  have h1 := hΦ ("I1", H) (List.mem_cons_self ..)
  have h2 := hΦ ("I2", K) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  simp only [List.map_cons, List.map_nil, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (near fH t).1, (rK t).1] at h1 h2
  obtain ⟨-, ⟨v1, v2⟩, e1, w, e2, hw⟩ := key t hF'.self_of_nhds hF'
  obtain ⟨a1, a2⟩ := L.hasDerivAt_symbolicDerivative (holes := []) (ρ := Function.update env "x" t) env Φ t (by simp)
    (fun n hn _ => Function.update_of_ne hn _ _) (by simp) V V' hV v1 v2 (IsDifferentiableExponentialTerm.of_exponentsAreFreeOfVariable _ xV)
  obtain ⟨b1, b2⟩ := hw Φ h2
  have rV : ∀ v, assignmentWithIntegralValues env [] Φ "x" v = Function.update env "x" v := fun v => by simp [assignmentWithIntegralValues]
  simp only [rV] at a1 a2
  simp only [List.map_cons, List.map_nil]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · filter_upwards [hF'.eventually_nhds] with v hv
    have hk := (key v hv.self_of_nhds hv).1
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((near fH v).2.2 hk.1)
    · rw [List.mem_singleton.1 hi]
      exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((rK v).2.2 hk.2)
  · filter_upwards [a2, b2] with v hv hw
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    rcases hR with rfl | rfl
    · exact ⟨⟨(near fV v).2.2 hv, trivial⟩, (rT v).2.2 hw⟩
    · exact ⟨⟨trivial, (near fV v).2.2 hv⟩, (rT v).2.2 hw⟩
  · have h3 := (a1.mul h1).add b1
    have e : ∀ v, evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) R =
        exprValue I P (Function.update env "x" v) V * Φ "I1" v +
          exprValue I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) T := by
      intro v
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      rcases hR with rfl | rfl
      · change exprValue I P _ V * assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v "I1" + exprValue I P _ T = _
        rw [(near fV v).1, (rT v).1, r1]
      · change assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v "I1" * exprValue I P _ V + exprValue I P _ T = _
        rw [(near fV v).1, (rT v).1, r1, mul_comm]
    simp only [e, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    refine h3.congr_deriv ?_
    linear_combination e1 + e2

/-- **Integration by parts with an integral in the next integrand.**  The result is
`V u + T` with `u = ∫ H` and `T` a multiple of `∫ K`, where `K` contains `u`.  At every point where
the integrand is defined, `V H` must be the integrand, and `V' y + T' = 0` for every value `y`
of `u`. -/
theorem InterpretationLaws.shared_integral_reduction_holds [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition}
    {F V V' H K T T' R : Expr}
    (hR : R = .app2 .add (.app2 .mul V (.var "I1")) T ∨
      R = .app2 .add (.app2 .mul (.var "I1") V) T)
    (hV : symbolicDerivative "x" [] V = some V') (hT : symbolicDerivative "x" ["I2"] T = some T')
    (hx : (exponentsAreFreeOfVariable "x" V = true ∧ exponentsAreFreeOfVariable "x" T = true) ∧
      containsNoIntegral ["I1", "I2"] V = true ∧ containsNoIntegral ["I1", "I2"] H = true ∧
        containsNoIntegral ["I2"] K = true ∧ containsNoIntegral ["I1"] T = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) → ∀ y z : 𝕜,
        z = exprValue I P (Function.update (Function.update env "x" x) "I1" y) K →
        (TermIsDefined I P (Function.update env "x" x) H ∧
          TermIsDefined I P (Function.update (Function.update env "x" x) "I1" y) K) ∧
        (TermIsDefined I P (Function.update env "x" x) V ∧ IsDifferentiableTerm I P "x" (Function.update env "x" x) V) ∧
        (TermIsDefined I P (Function.update (Function.update env "x" x) "I2" z) T ∧
          IsDifferentiableTerm I P "x" (Function.update (Function.update env "x" x) "I2" z) T) ∧
        exprValue I P (Function.update env "x" x) V * exprValue I P (Function.update env "x" x) H =
          exprValue I P (Function.update env "x" x) F ∧
        exprValue I P (Function.update env "x" x) V' * y +
          exprValue I P (Function.update (Function.update env "x" x) "I2" z) T' = 0) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs F R [("I1", H), ("I2", K)] := by
  refine L.shared_integral_reduction_holds_of_linear_term hR hV ⟨hx.1.1, hx.2⟩ fun env hc x hF hN y z hz => ?_
  obtain ⟨a1, a2, ⟨t1, t2⟩, a3, a4⟩ := h env hc x hF hN y z hz
  refine ⟨a1, a2, a3, _, a4, fun Φ h2 => ?_⟩
  exact L.hasDerivAt_symbolicDerivative (holes := ["I2"])
    (ρ := Function.update (Function.update env "x" x) "I2" z) env Φ x (by simp)
    (fun n hn hn' => by
      rw [Function.update_of_ne (by simpa using hn'), Function.update_of_ne hn])
    (by simpa using h2) T T' hT t1 t2 (IsDifferentiableExponentialTerm.of_exponentsAreFreeOfVariable _ hx.1.2)

/-- `shared_integral_reduction_holds`, where the coefficient `C` of the last integral contains the variable and
has the derivative `C' = 0`; it is constant between two points where it is not defined. -/
theorem InterpretationLaws.shared_integral_rewriting_holds [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition}
    {F V V' H K C C' T R : Expr}
    (hR : R = .app2 .add (.app2 .mul V (.var "I1")) T ∨
      R = .app2 .add (.app2 .mul (.var "I1") V) T)
    (hV : symbolicDerivative "x" [] V = some V') (hT : symbolicDerivative "x" [] C = some C')
    (hx : (exponentsAreFreeOfVariable "x" V = true ∧ exponentsAreFreeOfVariable "x" C = true ∧ containsNoIntegral ["I2"] C = true) ∧
      containsNoIntegral ["I1", "I2"] V = true ∧ containsNoIntegral ["I1", "I2"] H = true ∧
        containsNoIntegral ["I2"] K = true ∧ containsNoIntegral ["I1"] T = true)
    (s : 𝕜) (hs : s = 1 ∧ T = .app2 .mul C (.var "I2") ∨
      s = -1 ∧ T = .app2 .mul (.int (-1)) (.app2 .mul C (.var "I2")))
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) → ∀ y z : 𝕜,
        z = exprValue I P (Function.update (Function.update env "x" x) "I1" y) K →
        (TermIsDefined I P (Function.update env "x" x) H ∧
          TermIsDefined I P (Function.update (Function.update env "x" x) "I1" y) K) ∧
        (TermIsDefined I P (Function.update env "x" x) V ∧ IsDifferentiableTerm I P "x" (Function.update env "x" x) V) ∧
        (TermIsDefined I P (Function.update env "x" x) C ∧ IsDifferentiableTerm I P "x" (Function.update env "x" x) C) ∧
        exprValue I P (Function.update env "x" x) V * exprValue I P (Function.update env "x" x) H =
          exprValue I P (Function.update env "x" x) F ∧
        exprValue I P (Function.update env "x" x) C' = 0 ∧
        exprValue I P (Function.update env "x" x) V' * y +
          s * (exprValue I P (Function.update env "x" x) C * z) = 0) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs F R [("I1", H), ("I2", K)] := by
  refine L.shared_integral_reduction_holds_of_linear_term hR hV ⟨hx.1.1, hx.2⟩ fun env hc x hF hN y z hz => ?_
  obtain ⟨a1, a2, ⟨t1, t2⟩, a3, a4, a5⟩ := h env hc x hF hN y z hz
  refine ⟨a1, a2, a3, _, a5, fun Φ h2 => ?_⟩
  obtain ⟨b1, b2⟩ := L.hasDerivAt_symbolicDerivative (holes := []) (ρ := Function.update env "x" x) env Φ x
    (by simp) (fun n hn _ => Function.update_of_ne hn _ _) (by simp) C C' hT t1 t2
    (IsDifferentiableExponentialTerm.of_exponentsAreFreeOfVariable _ hx.1.2.1)
  have rC : ∀ v, assignmentWithIntegralValues env [] Φ "x" v = Function.update env "x" v := fun v => by simp [assignmentWithIntegralValues]
  simp only [rC, a4] at b1 b2
  have near : ∀ v, exprValue I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) C = exprValue I P (Function.update env "x" v) C ∧
      (TermIsDefined I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) C ↔ TermIsDefined I P (Function.update env "x" v) C) := by
    intro v
    refine L.exprValue_congr_assignment C fun n hn => ?_
    have h' := List.all_eq_true.1 hx.1.2.2 n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, h', ite_false]
  have r2 : ∀ v, assignmentWithIntegralValues env ["I2"] Φ "x" v "I2" = Φ "I2" v := fun v => by simp [assignmentWithIntegralValues]
  have b3 := b1.mul h2
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, b2.mono fun v hv => ⟨(near v).2.2 hv, trivial⟩⟩
    have e : (fun v => exprValue I P (assignmentWithIntegralValues env ["I2"] Φ "x" v) (.app2 .mul C (.var "I2"))) =
        fun v => exprValue I P (Function.update env "x" v) C * Φ "I2" v := by
      funext v
      change exprValue I P _ C * assignmentWithIntegralValues env ["I2"] Φ "x" v "I2" = _
      rw [(near v).1, r2]
    rw [e]
    exact b3.congr_deriv (by ring)
  · refine ⟨?_, b2.mono fun v hv => ⟨trivial, (near v).2.2 hv, trivial⟩⟩
    have e : (fun v => exprValue I P (assignmentWithIntegralValues env ["I2"] Φ "x" v)
          (.app2 .mul (.int (-1)) (.app2 .mul C (.var "I2")))) =
        fun v => -1 * (exprValue I P (Function.update env "x" v) C * Φ "I2" v) := by
      funext v
      change ((-1 : ℤ) : 𝕜) * (exprValue I P _ C * assignmentWithIntegralValues env ["I2"] Φ "x" v "I2") = _
      rw [(near v).1, r2]
      push_cast
      ring
    rw [e]
    exact (b3.const_mul (-1)).congr_deriv (by ring)

/-- If a rule by parts holds, its second integrand is defined near every point where the integrand
is: at one point, both integrands always have an antiderivative, a linear function.  With this a
condition on a function `u` of the rule is shown to be necessary. -/
theorem exists_second_integrand_defined_of_shared_reduction {cs : List Condition} {F G H K : Expr}
    (h : SharedIntegralReductionHoldsForAllExponents I P "x" cs F G [("I1", H), ("I2", K)])
    (hH : containsNoIntegral ["I1", "I2"] H = true) (hK : containsNoIntegral ["I2"] K = true) (env : String → 𝕜)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) :
    ∃ Φ : String → 𝕜 → 𝕜, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" v) K := by
  have line : ∀ c : 𝕜, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id t).const_mul c
  let Ψ : String → 𝕜 → 𝕜 := fun _ v => evalWithPowers I P (Function.update env "x" t) H * v
  let k := evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Ψ "x" t) K
  let Φ : String → 𝕜 → 𝕜 := fun n => if n = "I2" then fun v => k * v else Ψ n
  have e : evalWithPowers I P (assignmentWithIntegralValues env ["I1", "I2"] Φ "x" t) K = k := by
    refine evalWithPowers_congr I P K fun n hn => ?_
    have h' := List.all_eq_true.1 hK n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_singleton] at h'
    by_cases hx : n = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp [assignmentWithIntegralValues, Function.update_of_ne hx, Φ, h']
  refine ⟨Φ, (h env hc t hF Φ fun i hi => ?_).1 ("I2", K) (by simp)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simp only [List.map_cons, List.map_nil, (evalWithPowers_assignmentWithIntegralValues_of_containsNoIntegral hH env Φ t).1]
    exact line _
  · simp only [List.map_cons, List.map_nil, e]
    exact line k

end OSR.Toolkit
