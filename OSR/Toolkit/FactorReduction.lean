module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# A factor with derivative zero in front of an integral

Many of Rubi's results are `C(x) ∫ H(x) dx`, where `C` contains the variable but is locally
constant, for instance `C = (a sin x) ^ m (b csc x) ^ m`.  Such a rule holds if, wherever the
integrand is defined, `C` is defined and differentiable with derivative zero and `C H` is the
integrand (`InterpretationLaws.reduction_holds_of_pulled_out_factor`).
-/

namespace OSR.Toolkit.InterpretationLaws

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule whose result is the factor in front of the integral of the result of `r`. -/
def constantFactorRule (r : CalculusRule) : CalculusRule :=
  { r with result := match r.result with | .app2 .mul c _ => c | e => e, integrals := [] }

/-- **A locally constant factor.**  Wherever the integrand is defined, the derivative `C'` of the
factor `C` must be zero and `C H` must be the integrand.  Both are one equation: `C' ψ + C H = F`
for all `ψ`. -/
theorem reduction_holds_of_pulled_out_factor [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition} {F C H : Expr} {n : String}
    (C' : Expr) (hC : symbolicDerivative "x" [] C = some C')
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true ∧ exponentsAreFreeOfVariable "x" C = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
        AllIntegrandsDefined I P (Function.update env "x" x) [(n, H)] ∧
          (TermIsDefined I P (Function.update env "x" x) C ∧
            IsDifferentiableTerm I P "x" (Function.update env "x" x) C) ∧
          ∀ ψ : 𝕜, exprValue I P (Function.update env "x" x) C' * ψ +
            exprValue I P (Function.update env "x" x) C * exprValue I P (Function.update env "x" x) H =
              exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  intro env hc t hF
  have hc' : ∀ cs : List Condition, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hN : ∀ᶠ v in 𝓝 t, ∀ᶠ w in 𝓝 v, TermIsDefined I P (Function.update env "x" w) F :=
    (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv).eventually_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact (hF.and hN).mono fun v hv =>
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h env (hc' cs hc) v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1) hv.2).1.1
  obtain ⟨-, ⟨h2, h3⟩, h4⟩ :=
    h env (hc' cs hc) t ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds) hN.self_of_nhds
  obtain ⟨d1, d2⟩ := L.hasDerivAt_symbolicDerivative (holes := []) (ρ := Function.update env "x" t) env Φ t (by simp)
    (fun m hm _ => Function.update_of_ne hm _ _) (by simp) C C' hC h2 h3
    (IsDifferentiableExponentialTerm.of_exponentsAreFreeOfVariable _ hn.2.2)
  have e : ∀ v, exprValue I P (assignmentWithIntegralValues env [n] Φ "x" v) C = exprValue I P (assignmentWithIntegralValues env [] Φ "x" v) C ∧
      (TermIsDefined I P (assignmentWithIntegralValues env [n] Φ "x" v) C ↔ TermIsDefined I P (assignmentWithIntegralValues env [] Φ "x" v) C) := fun v => by
    refine L.exprValue_congr_assignment C fun m hm => ?_
    have hm' := List.all_eq_true.1 hn.2.1 m hm
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hm'
    by_cases hx : m = "x"
    · subst hx
      simp [assignmentWithIntegralValues]
    · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, hm', List.not_mem_nil, ite_false]
  have hv : ∀ v, assignmentWithIntegralValues env [n] Φ "x" v n = Φ n v := fun v => by
    simp [assignmentWithIntegralValues, Function.update_of_ne hn.1]
  refine ⟨d2.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ⟨(e v).2.2 hv, trivial⟩, ?_⟩
  have hd := d1.mul (hΦ (n, H) (by simp))
  have hf : (fun v => evalWithPowers I P (assignmentWithIntegralValues env [n] Φ "x" v) (.app2 .mul C (.var n))) =
      fun v => exprValue I P (assignmentWithIntegralValues env [] Φ "x" v) C * Φ n v := funext fun v => by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (e v).1, ← hv v]
    rfl
  have h0 : exprValue I P (assignmentWithIntegralValues env [] Φ "x" t) C = exprValue I P (Function.update env "x" t) C := by
    refine (L.exprValue_congr_assignment C fun m hm => ?_).1
    simp [assignmentWithIntegralValues]
  show HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env [n] Φ "x" v) (.app2 .mul C (.var n))) _ t
  rw [hf]
  refine hd.congr_deriv ?_
  rw [h0, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  exact h4 _

end OSR.Toolkit.InterpretationLaws
