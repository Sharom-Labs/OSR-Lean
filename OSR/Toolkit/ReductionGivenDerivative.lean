module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-!
# Reductions `A + C ∫ H dx` with given derivatives

For results whose derivative `derivE` does not compute: `A` contains a sum over coefficients or a remainder of
polynomials, read at `x`, or `C` contains `x` and has the derivative 0.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- **The result `A + C ∫ H dx`**, where the derivative `A'` of `A` is given and that of `C` is 0. -/
theorem InterpretationLaws.reduction_holds_of_given_derivative (L : InterpretationLaws I P) {n : String} {cs : List Condition} {F A C H : Expr}
    (hn : n ≠ "x" ∧ containsNoIntegral [n] A = true ∧ containsNoIntegral [n] C = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜, TermIsDefined I P (Function.update env "x" t) F →
      ∃ A' : 𝕜, HasDerivAt (fun v => exprValue I P (Function.update env "x" v) A) A' t ∧
        HasDerivAt (fun v => exprValue I P (Function.update env "x" v) C) 0 t ∧
        (TermIsDefined I P (Function.update env "x" t) A ∧ TermIsDefined I P (Function.update env "x" t) C ∧
          TermIsDefined I P (Function.update env "x" t) H) ∧
        A' + exprValue I P (Function.update env "x" t) C * exprValue I P (Function.update env "x" t) H =
          exprValue I P (Function.update env "x" t) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add A (.app2 .mul C (.var n))) [(n, H)] := by
  obtain ⟨hx, hA, hC⟩ := hn
  intro env hc t hF
  have e : ∀ {B : Expr}, containsNoIntegral [n] B = true → ∀ v z,
      exprValue I P (Function.update (fun k => if k = n then z else env k) "x" v) B =
        exprValue I P (Function.update env "x" v) B ∧
      (TermIsDefined I P (Function.update (fun k => if k = n then z else env k) "x" v) B ↔
        TermIsDefined I P (Function.update env "x" v) B) := fun {B} hB v z => L.exprValue_congr_assignment B fun m hm => by
    have : m ≠ n := by simpa using List.all_eq_true.1 hB m hm
    by_cases k : m = "x" <;> simp_all
  refine L.recurrence_one_at ?_
  filter_upwards [hF] with s hs
  obtain ⟨A', h1, h2, ⟨h3, h4, h5⟩, h6⟩ := h env (L.allConditionsHold_of_conditions hc) s ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hs)
  refine ⟨_, _, A', fun v z => ?_, h1, h2, h5, fun z => ⟨(e hA s z).2.2 h3, (e hC s z).2.2 h4, trivial⟩, h6⟩
  change exprValue I P _ A + exprValue I P _ C * _ = _
  rw [(e hA v z).1, (e hC v z).1]
  simp [exprValue, Function.update_of_ne hx]

/-- The value of an expression without `x` is constant in `x`. -/
theorem InterpretationLaws.hasDerivAt_zero_of_isConstantCoefficient (L : InterpretationLaws I P) {C : Expr} (hC : isConstantCoefficient "x" [] C = true) (env : String → 𝕜) (t : 𝕜) :
    HasDerivAt (fun v => exprValue I P (Function.update env "x" v) C) 0 t := by
  refine (hasDerivAt_const t (exprValue I P env C)).congr_of_eventuallyEq (.of_forall fun v => ?_)
  refine (L.exprValue_congr_assignment C fun m hm => ?_).1
  have : m ≠ "x" := by simpa [isConstantCoefficient] using List.all_eq_true.1 hC m hm
  simp [this]

end OSR.Toolkit
