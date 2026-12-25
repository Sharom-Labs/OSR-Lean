module

public import OSR.FractionalPower.Toolkit
public import OSR.Heads.ImaginaryUnit
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.PowersOfSquares

@[expose] public section

/-!
# Rules with the imaginary unit

`imaginaryVar z e` is `e` with the variable `z` in place of the head `nums1#i`.  A rule with the
head holds over ℂ if the rule with the variable holds under the condition `z ^ 2 = -1`
(`reductionHoldsForAllExponents_imaginary`), and that rule has no head, so `InterpretationLaws.reduction_holds` applies to it.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `z` in place of the imaginary unit. -/
def substituteImaginaryVariable (z : String) : Expr → Expr
  | .app1 o a => .app1 o (substituteImaginaryVariable z a)
  | .app2 o a b => .app2 o (substituteImaginaryVariable z a) (substituteImaginaryVariable z b)
  | .pow a b => .pow (substituteImaginaryVariable z a) (substituteImaginaryVariable z b)
  | .head s as => if s = ⟨"nums1", "i"⟩ ∧ as = .nil then .var z else .head s as
  | e => e

/-- The only head in `e` is the imaginary unit, and `z` does not occur. -/
def hasOnlyImaginaryUnitHead (z : String) : Expr → Bool
  | .var n => n ≠ z
  | .int _ | .const _ => true
  | .app1 _ a => hasOnlyImaginaryUnitHead z a
  | .app2 _ a b | .pow a b => hasOnlyImaginaryUnitHead z a && hasOnlyImaginaryUnitHead z b
  | .head s as => s = ⟨"nums1", "i"⟩ ∧ as = .nil
  | _ => false

/-- `substituteImaginaryVariable` for a condition. -/
def substituteImaginaryVariableInCondition (z : String) : Condition → Condition
  | .ne a b => .ne (substituteImaginaryVariable z a) (substituteImaginaryVariable z b)
  | .gt a b => .gt (substituteImaginaryVariable z a) (substituteImaginaryVariable z b)
  | .eq a b => .eq (substituteImaginaryVariable z a) (substituteImaginaryVariable z b)
  | .ge a b => .ge (substituteImaginaryVariable z a) (substituteImaginaryVariable z b)
  | .int a => .int (substituteImaginaryVariable z a)
  | .nint a => .nint (substituteImaginaryVariable z a)
  | .rat a => .rat (substituteImaginaryVariable z a)
  | .nrat a => .nrat (substituteImaginaryVariable z a)
  | .or c d => .or (substituteImaginaryVariableInCondition z c) (substituteImaginaryVariableInCondition z d)
  | c => c

/-- `hasOnlyImaginaryUnitHead` for a condition. -/
def conditionHasOnlyImaginaryUnitHead (z : String) : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => hasOnlyImaginaryUnitHead z a && hasOnlyImaginaryUnitHead z b
  | .int a | .nint a | .rat a | .nrat a => hasOnlyImaginaryUnitHead z a
  | .or c d => conditionHasOnlyImaginaryUnitHead z c && conditionHasOnlyImaginaryUnitHead z d
  | .pred _ _ _ _ | .defined _ => false

/-- The rule with `z` in place of the imaginary unit, and the condition `z ^ 2 = -1`. -/
def _root_.OSR.Calculus.CalculusRule.withImaginaryVariable (r : CalculusRule) (z : String) : CalculusRule := { r with
  body := substituteImaginaryVariable z r.body
  result := substituteImaginaryVariable z r.result
  integrals := r.integrals.map fun i => (i.1, substituteImaginaryVariable z i.2)
  conditions := .eq (.pow (.var z) (.int 2)) (.int (-1)) :: r.conditions.map (substituteImaginaryVariableInCondition z) }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {z : String}
  {ι : 𝕜} {A B : String → 𝕜}

/-- `B` has the value `ι` for `z`, and the values of `A` for the other variables. -/
structure AssignmentAbstractsImaginaryUnit (ι : 𝕜) (z : String) (A B : String → 𝕜) : Prop where
  value : B z = ι
  other : ∀ m, m ≠ z → B m = A m

theorem AssignmentAbstractsImaginaryUnit.eval (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (S : AssignmentAbstractsImaginaryUnit ι z A B) :
    ∀ {e : Expr}, hasOnlyImaginaryUnitHead z e = true → evalWithPowers I P A e = evalWithPowers I P B (substituteImaginaryVariable z e)
  | .var n, h => (S.other n (by simpa [hasOnlyImaginaryUnitHead] using h)).symm
  | .int _, _ | .const .pi, _ => rfl
  | .head s as, h => by
    obtain ⟨rfl, rfl⟩ : s = ⟨"nums1", "i"⟩ ∧ as = .nil := by simpa [hasOnlyImaginaryUnitHead] using h
    simp [substituteImaginaryVariable, evalWithPowers, evalArgumentsWithPowers, hι, S.value]
  | .app1 o a, h => by
    have := S.eval hι (e := a) h
    cases o <;> simp only [substituteImaginaryVariable, evalWithPowers, this]
  | .app2 o a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [hasOnlyImaginaryUnitHead] using h
    have h₁ := S.eval hι ha
    have h₂ := S.eval hι hb
    cases o <;> simp only [substituteImaginaryVariable, evalWithPowers, h₁, h₂]
  | .pow a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [hasOnlyImaginaryUnitHead] using h
    simp only [substituteImaginaryVariable, evalWithPowers, S.eval hι ha, S.eval hι hb]

theorem AssignmentAbstractsImaginaryUnit.definedWithPowers (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι)
    (hd : I.ext.headDefined ⟨"nums1", "i"⟩ []) (S : AssignmentAbstractsImaginaryUnit ι z A B) :
    ∀ {e : Expr}, hasOnlyImaginaryUnitHead z e = true → (e.closed = true → (substituteImaginaryVariable z e).closed = true) ∧
      ((substituteImaginaryVariable z e).closed = true → e.closed = true) ∧
      (DefinedWithPowers I P A e ↔ DefinedWithPowers I P B (substituteImaginaryVariable z e))
  | .var _, _ | .int _, _ | .const _, _ => ⟨id, id, Iff.rfl⟩
  | .head s as, h => by
    obtain ⟨rfl, rfl⟩ : s = ⟨"nums1", "i"⟩ ∧ as = .nil := by simpa [hasOnlyImaginaryUnitHead] using h
    simp [substituteImaginaryVariable, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, hd, Expr.closed]
  | .app1 o a, h => by
    obtain ⟨c₁, c₂, h₁⟩ := S.definedWithPowers hι hd (e := a) h
    have h₂ := S.eval (P := P) hι (e := a) h
    refine ⟨c₁, c₂, ?_⟩
    cases o <;> simp only [substituteImaginaryVariable, DefinedWithPowers, h₁, h₂]
  | .app2 o a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [hasOnlyImaginaryUnitHead] using h
    obtain ⟨c₁, c₂, h₁⟩ := S.definedWithPowers hι hd ha
    obtain ⟨c₃, c₄, h₂⟩ := S.definedWithPowers hι hd hb
    have h₃ := S.eval (P := P) hι ha
    have h₄ := S.eval (P := P) hι hb
    refine ⟨?_, ?_, ?_⟩
    · simp only [substituteImaginaryVariable, Expr.closed, Bool.and_eq_true]; exact And.imp c₁ c₃
    · simp only [substituteImaginaryVariable, Expr.closed, Bool.and_eq_true]; exact And.imp c₂ c₄
    · cases o <;> simp only [substituteImaginaryVariable, DefinedWithPowers, h₁, h₂, h₃, h₄]
  | .pow a b, h => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [hasOnlyImaginaryUnitHead] using h
    obtain ⟨c₁, c₂, h₁⟩ := S.definedWithPowers hι hd ha
    obtain ⟨c₃, c₄, h₂⟩ := S.definedWithPowers hι hd hb
    have h₃ := S.eval (P := P) hι ha
    have h₄ := S.eval (P := P) hι hb
    have c : (substituteImaginaryVariable z b).closed = b.closed := Bool.eq_iff_iff.2 ⟨c₄, c₃⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [substituteImaginaryVariable, Expr.closed, Bool.and_eq_true]; exact And.imp c₁ c₃
    · simp only [substituteImaginaryVariable, Expr.closed, Bool.and_eq_true]; exact And.imp c₂ c₄
    · simp only [substituteImaginaryVariable, DefinedWithPowers, h₁, h₂, h₃, h₄, c]

theorem AssignmentAbstractsImaginaryUnit.conditionHoldsWithPowers (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι)
    (hd : I.ext.headDefined ⟨"nums1", "i"⟩ []) (S : AssignmentAbstractsImaginaryUnit ι z A B) :
    ∀ {c : Condition}, conditionHasOnlyImaginaryUnitHead z c = true → ConditionHoldsWithPowers I P A c → ConditionHoldsWithPowers I P B (substituteImaginaryVariableInCondition z c)
  | .or c d, h, h' => by
    obtain ⟨hc, hd'⟩ : _ ∧ _ := by simpa [conditionHasOnlyImaginaryUnitHead] using h
    exact h'.imp (S.conditionHoldsWithPowers hι hd hc) (S.conditionHoldsWithPowers hι hd hd')
  | .ne a b, h, h' | .gt a b, h, h' | .eq a b, h, h' | .ge a b, h, h' => by
    obtain ⟨ha, hb⟩ : _ ∧ _ := by simpa [conditionHasOnlyImaginaryUnitHead] using h
    simpa only [substituteImaginaryVariableInCondition, ConditionHoldsWithPowers, (S.definedWithPowers (P := P) hι hd ha).2.2,
      (S.definedWithPowers (P := P) hι hd hb).2.2, S.eval (P := P) hι ha, S.eval (P := P) hι hb] using h'
  | .int a, h, h' | .nint a, h, h' | .rat a, h, h' | .nrat a, h, h' => by
    simpa only [substituteImaginaryVariableInCondition, ConditionHoldsWithPowers, (S.definedWithPowers (P := P) hι hd (e := a) h).2.2,
      S.eval (P := P) hι (e := a) h] using h'

/-- Euler's formula, for both square roots of `-1`. -/
structure EulerFormulaLaw (I : FieldInterpretation 𝕜) : Prop where
  exp_mul : ∀ ι u : 𝕜, ι ^ 2 = -1 → I.exp (ι * u) = I.cos u + ι * I.sin u

theorem EulerFormulaLaw.exp (H : EulerFormulaLaw I) {u v : 𝕜} (hs : ι ^ 2 = -1) (h : v = ι * u) :
    I.exp v = I.cos u + ι * I.sin u := h ▸ H.exp_mul ι u hs

theorem EulerFormulaLaw.exp_neg (H : EulerFormulaLaw I) {u v : 𝕜} (hs : ι ^ 2 = -1) (h : v = -(ι * u)) :
    I.exp v = I.cos u - ι * I.sin u := by
  rw [h, ← neg_mul, H.exp_mul (-ι) u (by rw [neg_sq, hs]), neg_mul, sub_eq_add_neg]

theorem EulerFormulaLaw.complexWithHeads (E : HeadInterpretation ℂ) : EulerFormulaLaw (FieldInterpretation.complex.withHeadInterpretation E) where
  exp_mul ι u hs := by
    show Complex.exp (ι * u) = Complex.cos u + ι * Complex.sin u
    have h : (ι - Complex.I) * (ι + Complex.I) = 0 := by linear_combination hs - Complex.I_sq
    rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h, mul_comm, Complex.exp_mul_I, mul_comm (Complex.sin u)]
    · rw [eq_neg_of_add_eq_zero_left h, show -Complex.I * u = -u * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring

/-- A rule with the imaginary unit follows from the rule with a variable `z`, `z ^ 2 = -1`. -/
theorem reductionHoldsForAllExponents_imaginary (K : PowerDerivativeLaws I P) (hι : I.ext.head ⟨"nums1", "i"⟩ [] = ι)
    (hd : I.ext.headDefined ⟨"nums1", "i"⟩ []) (hs : ι ^ 2 = -1) {x : String} (r : CalculusRule)
    (hz : z ≠ x ∧ z ∉ r.integrals.map (·.1))
    (ok : (r.conditions.all (conditionHasOnlyImaginaryUnitHead z) && hasOnlyImaginaryUnitHead z r.body &&
      hasOnlyImaginaryUnitHead z r.result && r.integrals.all fun i => hasOnlyImaginaryUnitHead z i.2) = true)
    (h : ReductionHoldsForAllExponents I P x (r.withImaginaryVariable z).conditions (r.withImaginaryVariable z).body
      (r.withImaginaryVariable z).result (r.withImaginaryVariable z).integrals) :
    ReductionHoldsForAllExponents I P x r.conditions r.body r.result r.integrals := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨okc, okF⟩, okG⟩, oki⟩ := ok
  intro env hc t hF
  have S0 : AssignmentAbstractsImaginaryUnit ι z env (Function.update env z ι) :=
    ⟨Function.update_self .., fun m hm => Function.update_of_ne hm ..⟩
  have S : ∀ v, AssignmentAbstractsImaginaryUnit ι z (Function.update env x v)
      (Function.update (Function.update env z ι) x v) := fun v =>
    ⟨by rw [Function.update_of_ne hz.1, Function.update_self], fun m hm => by
      by_cases hx : m = x
      · rw [hx, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hx, Function.update_of_ne hx, Function.update_of_ne hm]⟩
  have hn : (r.withImaginaryVariable z).integrals.map (·.1) = r.integrals.map (·.1) := by
    simp [CalculusRule.withImaginaryVariable, Function.comp_def]
  have T : ∀ Φ v, AssignmentAbstractsImaginaryUnit ι z (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ x v)
      (assignmentWithIntegralValues (Function.update env z ι) (r.integrals.map (·.1)) Φ x v) := fun Φ v =>
    ⟨by simp only [assignmentWithIntegralValues, Function.update_of_ne hz.1, hz.2, ite_false, Function.update_self],
      fun m hm => by
        by_cases hx : m = x
        · simp only [assignmentWithIntegralValues, hx, Function.update_self]
        · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, Function.update_of_ne hm]⟩
  obtain ⟨h₁, h₂⟩ := h (Function.update env z ι) (fun c hc' => by
      rcases List.mem_cons.1 hc' with rfl | hc'
      · refine ⟨⟨trivial, trivial, .inl ⟨rfl, 2, by simp [evalWithPowers], fun h => absurd h (by decide)⟩⟩,
          trivial, ?_⟩
        have := K.pow_int ι 2
        simpa [evalWithPowers, hs] using this
      · obtain ⟨c, h, rfl⟩ := List.mem_map.1 hc'
        exact S0.conditionHoldsWithPowers hι hd (okc c h) (hc c h)) t
    (hF.mono fun v => ((S v).definedWithPowers hι hd okF).2.2.1)
  refine ⟨fun i hi => (h₁ _ (List.mem_map_of_mem hi)).mono fun v =>
    ((S v).definedWithPowers hι hd (oki i hi)).2.2.2, fun Φ hΦ => ?_⟩
  obtain ⟨h₃, h₄⟩ := h₂ Φ fun i hi => by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hi
    have := hΦ i hi'
    rwa [(S t).eval hι (oki i hi')] at this
  rw [hn] at h₃ h₄
  refine ⟨h₃.mono fun v => ((T Φ v).definedWithPowers hι hd okG).2.2.2, ?_⟩
  rw [(S t).eval hι okF]
  exact h₄.congr_of_eventuallyEq (.of_forall fun v => (T Φ v).eval hι okG)

/-- `reductionHoldsForAllExponents_imaginary` for the statement of a rule over ℂ. -/
theorem reductionHoldsForAllExponents_imaginary_complex {hs : List HeadSemantics} {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex hs) (hi : Heads.imaginaryUnit ∈ hs) {x : String} (r : CalculusRule)
    (hz : z ≠ x ∧ z ∉ r.integrals.map (·.1))
    (ok : (r.conditions.all (conditionHasOnlyImaginaryUnitHead z) && hasOnlyImaginaryUnitHead z r.body &&
      hasOnlyImaginaryUnitHead z r.result && r.integrals.all fun i => hasOnlyImaginaryUnitHead z i.2) = true)
    (h : ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x
      (r.withImaginaryVariable z).conditions (r.withImaginaryVariable z).body (r.withImaginaryVariable z).result
      (r.withImaginaryVariable z).integrals) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x r.conditions r.body
      r.result r.integrals :=
  reductionHoldsForAllExponents_imaginary (PowerDerivativeLaws.complexWithHeads E) (imaginaryUnit_complex hi hE).1
    (imaginaryUnit_complex hi hE).2 Complex.I_sq r hz ok h

end OSR.FractionalPower
