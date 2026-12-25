module

public import OSR.HeadSemantics
import Mathlib.Data.String.Basic
import OSR.Toolkit.RealTrigRule

@[expose] public section

/-!
# Rules with a free factor `ff[e, f]`, over ℝ

RUBI's `FreeFactors[Tan[e + f x], x]` is stated as an arbitrary value `ff[e, f]`. Such a rule
holds for every open part if the rule with a variable `z` in place of `ff[e, f]` holds over ℝ.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `z` in place of every function metavariable. -/
def abstractFunctionVariables (z : String) : Expr → Expr
  | .app1 o a => .app1 o (abstractFunctionVariables z a)
  | .app2 o a b => .app2 o (abstractFunctionVariables z a) (abstractFunctionVariables z b)
  | .pow a b => .pow (abstractFunctionVariables z a) (abstractFunctionVariables z b)
  | .fn _ _ => .var z
  | e => e

/-- `abstractFunctionVariables` for a condition. -/
def abstractFunctionVariablesInCondition (z : String) : Condition → Condition
  | .ne a b => .ne (abstractFunctionVariables z a) (abstractFunctionVariables z b)
  | .gt a b => .gt (abstractFunctionVariables z a) (abstractFunctionVariables z b)
  | .eq a b => .eq (abstractFunctionVariables z a) (abstractFunctionVariables z b)
  | .ge a b => .ge (abstractFunctionVariables z a) (abstractFunctionVariables z b)
  | .int a => .int (abstractFunctionVariables z a)
  | .nint a => .nint (abstractFunctionVariables z a)
  | .rat a => .rat (abstractFunctionVariables z a)
  | .nrat a => .nrat (abstractFunctionVariables z a)
  | .defined a => .defined (abstractFunctionVariables z a)
  | .or c d => .or (abstractFunctionVariablesInCondition z c) (abstractFunctionVariablesInCondition z d)
  | c => c

/-- `u` is the only function metavariable in `e`, and `z` does not occur. -/
def SubtermCanBeAbstracted (u : Expr) (z : String) : Expr → Prop
  | .var n => n ≠ z
  | .int _ | .const _ => True
  | .app1 _ a => SubtermCanBeAbstracted u z a
  | .app2 _ a b => SubtermCanBeAbstracted u z a ∧ SubtermCanBeAbstracted u z b
  | .pow a b => SubtermCanBeAbstracted u z a ∧ SubtermCanBeAbstracted u z b
  | .fn g as => Expr.fn g as = u
  | _ => False

/-- `SubtermCanBeAbstracted` for a condition. -/
def AbstractableCondition (u : Expr) (z : String) : Condition → Prop
  | .ne a b | .gt a b | .eq a b | .ge a b => SubtermCanBeAbstracted u z a ∧ SubtermCanBeAbstracted u z b
  | .int a | .nint a | .rat a | .nrat a | .defined a => SubtermCanBeAbstracted u z a
  | .or c d => AbstractableCondition u z c ∧ AbstractableCondition u z d
  | .pred _ _ _ _ => False

variable {E : HeadInterpretation ℝ} {u : Expr} {z : String}

/-- `B` has the value of `u` in `A` for `z`, and the values of `A` for the other variables. -/
structure AssignmentAbstractsSubterm (E : HeadInterpretation ℝ) (u : Expr) (z : String) (A B : String → ℝ) : Prop where
  value : B z = evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A u
  defined : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A u
  other : ∀ m, m ≠ z → B m = A m

variable {A B : String → ℝ}

theorem AssignmentAbstractsSubterm.eval (S : AssignmentAbstractsSubterm E u z A B) : ∀ {e : Expr}, SubtermCanBeAbstracted u z e →
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A e =
      evalWithPowers FieldInterpretation.real PowerExtension.real B (abstractFunctionVariables z e)
  | .var _, h => (S.other _ h).symm
  | .int _, _ | .const .pi, _ => rfl
  | .fn g as, h => by
    have h : Expr.fn g as = u := h
    exact (S.value.trans (congrArg _ h.symm)).symm
  | .app1 o a, h => by
    have := S.eval (e := a) h
    cases o <;> simp only [abstractFunctionVariables, evalWithPowers, this] <;> rfl
  | .app2 o a b, h => by
    have h₁ := S.eval h.1
    have h₂ := S.eval h.2
    cases o <;> simp only [abstractFunctionVariables, evalWithPowers, h₁, h₂] <;> rfl
  | .pow a b, h => by
    have h₁ := S.eval h.1
    have h₂ := S.eval h.2
    simp only [abstractFunctionVariables, evalWithPowers, h₁, h₂]
    rfl

theorem closed_abstractFunctionVariables : ∀ {e : Expr}, (abstractFunctionVariables z e).closed = e.closed
  | .var _ | .int _ | .const _ | .fn _ _ | .nil | .cons _ _ | .head _ _ | .bind _ _ _ _ => rfl
  | .app1 _ a => closed_abstractFunctionVariables (e := a)
  | .app2 _ a b => by simp only [abstractFunctionVariables, Expr.closed, closed_abstractFunctionVariables]
  | .pow a b => by simp only [abstractFunctionVariables, Expr.closed, closed_abstractFunctionVariables]

theorem AssignmentAbstractsSubterm.definedWithPowers (S : AssignmentAbstractsSubterm E u z A B) : ∀ {e : Expr}, SubtermCanBeAbstracted u z e →
    (DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A e ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real B (abstractFunctionVariables z e))
  | .var _, _ | .int _, _ | .const _, _ => Iff.rfl
  | .fn g as, h => by
    have h : Expr.fn g as = u := h
    exact iff_of_true (h.symm ▸ S.defined) trivial
  | .app1 o a, h => by
    have h₁ := S.definedWithPowers (e := a) h
    have h₂ := S.eval (e := a) h
    cases o <;> simp only [abstractFunctionVariables, DefinedWithPowers, h₁, h₂] <;> rfl
  | .app2 o a b, h => by
    have h₁ := S.definedWithPowers h.1
    have h₂ := S.definedWithPowers h.2
    have h₃ := S.eval h.1
    have h₄ := S.eval h.2
    cases o <;> simp only [abstractFunctionVariables, DefinedWithPowers, h₁, h₂, h₃, h₄] <;> rfl
  | .pow a b, h => by
    have h₁ := S.definedWithPowers h.1
    have h₂ := S.definedWithPowers h.2
    have h₃ := S.eval h.1
    have h₄ := S.eval h.2
    simp only [abstractFunctionVariables, DefinedWithPowers, h₁, h₂, h₃, h₄, closed_abstractFunctionVariables]
    rfl

theorem AssignmentAbstractsSubterm.conditionHoldsWithPowers (S : AssignmentAbstractsSubterm E u z A B) : ∀ {c : Condition}, AbstractableCondition u z c →
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A c →
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real B (abstractFunctionVariablesInCondition z c)
  | .or c d, h, h' => h'.imp (S.conditionHoldsWithPowers h.1) (S.conditionHoldsWithPowers h.2)
  | .ne a b, h, h' | .gt a b, h, h' | .eq a b, h, h' | .ge a b, h, h' => by
    simp only [ConditionHoldsWithPowers, S.definedWithPowers h.1, S.definedWithPowers h.2, S.eval h.1, S.eval h.2] at h'
    exact h'
  | .int a, h, h' | .nint a, h, h' | .rat a, h, h' | .nrat a, h, h' | .defined a, h, h' => by
    simp only [ConditionHoldsWithPowers, S.definedWithPowers (e := a) h, S.eval (e := a) h] at h'
    exact h'

variable {x N : String} {cs : List Condition} {F H g κe e : Expr}

variable (E u z) in
/-- The value of `u` depends only on variables other than `x` and `N`. -/
def ValueIsIndependentOfVariables (x N : String) : Prop :=
  z ≠ x ∧ z ≠ N ∧ ∀ A A' : String → ℝ, (∀ m, m ≠ x → m ≠ N → A' m = A m) →
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A' u =
      evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A u ∧
    (DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A u →
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A' u)

theorem ValueIsIndependentOfVariables.args {f a b : String} (ha : a ≠ x) (ha' : a ≠ N) (hb : b ≠ x) (hb' : b ≠ N)
    (hz : z ≠ x) (hz' : z ≠ N) :
    ValueIsIndependentOfVariables E (.fn f (.cons (.var a) (.cons (.var b) .nil))) z x N := by
  refine ⟨hz, hz', fun A A' h => ?_⟩
  have h₁ := h a ha ha'
  have h₂ := h b hb hb'
  constructor
  · simp only [evalWithPowers, evalArgumentsWithPowers, h₁, h₂]
  · simp only [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h₁, h₂, imp_self]

variable (E u z) in
/-- The assignment for the rule with `z`. -/
noncomputable def assignmentWithAbstractedSubterm (env : String → ℝ) : String → ℝ :=
  Function.update env z (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env u)

theorem AssignmentAbstractsSubterm.of_assignmentWithAbstractedSubterm {env : String → ℝ}
    (hd : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env u) :
    AssignmentAbstractsSubterm E u z env (assignmentWithAbstractedSubterm E u z env) :=
  ⟨Function.update_self .., hd, fun _ h => Function.update_of_ne h ..⟩

theorem AssignmentAbstractsSubterm.of_update_assignmentWithAbstractedSubterm {env : String → ℝ} (hu : ValueIsIndependentOfVariables E u z x N)
    (hd : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env u) (v : ℝ) :
    AssignmentAbstractsSubterm E u z (Function.update env x v) (Function.update (assignmentWithAbstractedSubterm E u z env) x v) := by
  obtain ⟨h₁, h₂⟩ := hu.2.2 env (Function.update env x v) fun m h _ => Function.update_of_ne h ..
  refine ⟨?_, h₂ hd, fun m h => ?_⟩
  · rw [Function.update_of_ne hu.1, h₁]
    exact Function.update_self ..
  · by_cases hm : m = x
    · rw [hm, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hm, Function.update_of_ne hm]
      exact Function.update_of_ne h ..

/-- A substitution rule with a free factor `u` holds over ℝ with every open part if the rule with
the variable `z` in place of `u` holds over ℝ. -/
theorem substitutionHoldsForAllExponents_of_abstracted_expression (hN : N ≠ x) (hu : ValueIsIndependentOfVariables E u z x N)
    (hd : Condition.ne u (.int 0) ∈ cs) (hc : ∀ c ∈ cs, AbstractableCondition u z c)
    (hF : SubtermCanBeAbstracted u z F) (hH : SubtermCanBeAbstracted u z H) (hg : SubtermCanBeAbstracted u z g)
    (hκ : SubtermCanBeAbstracted u z κe)
    (h : SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real x (cs.map (abstractFunctionVariablesInCondition z))
      (abstractFunctionVariables z F) (.app2 .mul (abstractFunctionVariables z κe) (.var N)) [(N, abstractFunctionVariables z H)]
      [(N, abstractFunctionVariables z g)]) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) x cs F
      (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF'
  have hd := (hcs _ hd).1
  have S := AssignmentAbstractsSubterm.of_update_assignmentWithAbstractedSubterm hu hd
  have hs : ∀ v, substitutedValueAtWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env [(N, g)] x N v =
      substitutedValueAtWithPowers FieldInterpretation.real PowerExtension.real (assignmentWithAbstractedSubterm E u z env) [(N, abstractFunctionVariables z g)] x N v :=
    fun v => by
      simp only [substitutedValueAtWithPowers, List.lookup, beq_self_eq_true]
      exact (S v).eval hg
  have S₂ : ∀ Φ v, AssignmentAbstractsSubterm E u z
      (assignmentWithSubstitutedIntegralValuesWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env [N] [(N, g)] Φ x v)
      (assignmentWithSubstitutedIntegralValuesWithPowers FieldInterpretation.real PowerExtension.real (assignmentWithAbstractedSubterm E u z env) [N] [(N, abstractFunctionVariables z g)] Φ x
        v) := fun Φ v => by
    obtain ⟨h₁, h₂⟩ := hu.2.2 env
      (assignmentWithSubstitutedIntegralValuesWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env [N] [(N, g)] Φ x v)
      fun m h h' => by
        rw [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne h, ite_eq_right (by simpa using h')]
    refine ⟨?_, h₂ hd, fun m h => ?_⟩
    · rw [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne hu.1, ite_eq_right (by simpa using hu.2.1), h₁]
      exact Function.update_self ..
    · by_cases hm : m = x
      · rw [hm, assignmentWithSubstitutedIntegralValuesWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_self, Function.update_self]
      rw [assignmentWithSubstitutedIntegralValuesWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne hm, Function.update_of_ne hm]
      by_cases hm' : m = N
      · rw [hm', ite_eq_left (List.mem_singleton_self N), ite_eq_left (List.mem_singleton_self N), hs]
      · rw [ite_eq_right (by simpa using hm'), ite_eq_right (by simpa using hm')]
        exact Function.update_of_ne h ..
  have hG : SubtermCanBeAbstracted u z (.app2 .mul κe (.var N)) := ⟨hκ, hu.2.1.symm⟩
  obtain ⟨h₁, h₂⟩ := h (assignmentWithAbstractedSubterm E u z env) (fun c hc' => by
      obtain ⟨c, h, rfl⟩ := List.mem_map.1 hc'
      exact (AssignmentAbstractsSubterm.of_assignmentWithAbstractedSubterm hd).conditionHoldsWithPowers (hc c h) (hcs c h)) t
    (hF'.mono fun v => ((S v).definedWithPowers hF).1)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    obtain ⟨h₃, h₄⟩ := h₁ _ (List.mem_singleton_self _)
    refine ⟨h₃.mono fun v hv g' hg' => ?_, ?_⟩
    · obtain rfl : g = g' := by simpa using hg'
      exact ((S v).definedWithPowers hg).2 (hv _ (by simp))
    · rw [hs]
      exact h₄.mono fun v => ((S v).definedWithPowers hH).2
  · obtain ⟨h₃, h₄⟩ := h₂ Φ fun i hi => by
      obtain rfl := List.mem_singleton.1 hi
      have := hΦ _ (List.mem_singleton_self _)
      rwa [hs, (S _).eval hH] at this
    constructor
    · filter_upwards [h₃] with v hv
      exact ((S₂ Φ v).definedWithPowers hG).2 hv
    · rw [(S t).eval hF]
      exact h₄.congr_of_eventuallyEq (.of_forall fun v => (S₂ Φ v).eval hG)

/-- The same for a rule that leaves out the zeros of `e`. -/
theorem substitutionHolds_undefinedAtZerosOf_of_abstract (hN : N ≠ x) (hu : ValueIsIndependentOfVariables E u z x N)
    (hd : Condition.ne u (.int 0) ∈ cs) (hc : ∀ c ∈ cs, AbstractableCondition u z c)
    (hF : SubtermCanBeAbstracted u z F) (hH : SubtermCanBeAbstracted u z H) (hg : SubtermCanBeAbstracted u z g)
    (hκ : SubtermCanBeAbstracted u z κe) (he : SubtermCanBeAbstracted u z e)
    (h : ExcludedPointsAreIsolatedForAllExponents FieldInterpretation.real PowerExtension.real x (cs.map (abstractFunctionVariablesInCondition z)) (abstractFunctionVariables z F)
        [abstractFunctionVariables z e] ∧
      SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real x (cs.map (abstractFunctionVariablesInCondition z))
        (undefinedAtZerosOf (abstractFunctionVariables z F) [abstractFunctionVariables z e]) (.app2 .mul (abstractFunctionVariables z κe) (.var N))
        [(N, abstractFunctionVariables z H)] [(N, abstractFunctionVariables z g)]) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) x cs F [e] ∧
      SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) x cs (undefinedAtZerosOf F [e])
        (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  refine ⟨fun env hcs t hF' e' he' => ?_, substitutionHoldsForAllExponents_of_abstracted_expression hN hu hd hc
    ⟨hF, trivial, he⟩ hH hg hκ h.2⟩
  obtain rfl := List.mem_singleton.1 he'
  have hd := (hcs _ hd).1
  have S := AssignmentAbstractsSubterm.of_update_assignmentWithAbstractedSubterm hu hd
  refine (h.1 (assignmentWithAbstractedSubterm E u z env) (fun c hc' => ?_) t
    (hF'.mono fun v => ((S v).definedWithPowers hF).1) _ (List.mem_singleton_self _)).mono fun v hv => ?_
  · obtain ⟨c, h, rfl⟩ := List.mem_map.1 hc'
    exact (AssignmentAbstractsSubterm.of_assignmentWithAbstractedSubterm hd).conditionHoldsWithPowers (hc c h) (hcs c h)
  · rw [(S v).definedWithPowers he, (S v).eval he]
    exact hv

/-! ### Values -/

namespace RealRule

variable {a b c m p s t u w σ : ℝ}

theorem exists_int_of_exists_half_int (h : ∃ k : ℤ, m * 2⁻¹ = k) : ∃ k : ℤ, m = k :=
  h.imp' (2 * ·) fun k h => by
    push_cast
    linarith

theorem mul_inv_rpow_of_int (hm : ∃ k : ℤ, m = k) : (u * t⁻¹) ^ m = u ^ m * (t ^ m)⁻¹ := by
  obtain ⟨k, rfl⟩ := hm
  simp only [Real.rpow_intCast, mul_zpow, inv_zpow]

theorem sq_rpow (h : 0 ≤ w) : (w ^ 2) ^ p = w ^ (2 * p) := by
  rw [Real.rpow_mul h, Real.rpow_two]

theorem sq_rpow_sub (h : 0 < w) : (w ^ 2) ^ ((m + -1) * 2⁻¹) = w ^ m * w⁻¹ := by
  rw [sq_rpow h.le, show 2 * ((m + -1) * 2⁻¹) = m + -1 by ring, Real.rpow_add h,
    Real.rpow_neg_one]

theorem sq_rpow_add_one_div_two_eq_rpow_mul_self (h : 0 < w) : (w ^ 2) ^ ((m + 1) * 2⁻¹) = w ^ m * w := by
  rw [sq_rpow h.le, show 2 * ((m + 1) * 2⁻¹) = m + 1 by ring, Real.rpow_add h, Real.rpow_one]

theorem inv_abs_rpow (c m : ℝ) : |c⁻¹| ^ m = ((c ^ 2)⁻¹) ^ (m * 2⁻¹) := by
  rw [← inv_pow, ← sq_abs, sq_rpow (abs_nonneg _), show 2 * (m * 2⁻¹) = m by ring]

theorem inv_rpow_eq_inv_sq_rpow_half_of_even (h : ∃ k : ℤ, m * 2⁻¹ = k) :
    c⁻¹ ^ m = ((c ^ 2)⁻¹) ^ (m * 2⁻¹) := by
  rw [rpow_even h, inv_abs_rpow]

/-- `(d / c) ^ m = (d σ) ^ m (1 / c ^ 2) ^ (m / 2)`. -/
theorem div_rpow_eq_mul_sign_rpow_mul {d : ℝ} (hd : d ≠ 0) (hc : c ≠ 0) (hσ : c = σ * |c|) (hσ₂ : σ ^ 2 = 1)
    (hσ₀ : σ ≠ 0) (h : 0 < d * c⁻¹ ∨ d * c⁻¹ ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (d * c⁻¹) ^ m = (d * σ) ^ m * ((c ^ 2)⁻¹) ^ (m * 2⁻¹) := by
  have hc' : c⁻¹ = σ * |c⁻¹| := by
    have := abs_ne_zero.2 hc
    rw [abs_inv]
    nth_rw 1 [hσ]
    field_simp
    exact hσ₂.symm
  rw [(rpow_mul_of_eq_sign_mul_abs hd (inv_ne_zero hc) hc' hσ₀ h).1, inv_abs_rpow]

/-- `a + (a + b) tan²`. -/
theorem add_mul_tan_sq_eq (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) (a b : ℝ) :
    a + (a + b) * (s * c⁻¹) ^ 2 = (a + b * s ^ 2) * (c ^ 2)⁻¹ := by
  field_simp
  linear_combination a * h

theorem add_tan_sq_add_tan_pow_four_eq (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) (a b : ℝ) :
    a + 2 * a * (s * c⁻¹) ^ 2 + (a + b) * (s * c⁻¹) ^ 4 = (a + b * s ^ 4) * (c ^ 2)⁻¹ ^ 2 := by
  field_simp
  linear_combination a * (s ^ 2 + c ^ 2 + 1) * h

theorem sec_pow_four_add_tan_pow_four_eq (hc : c ≠ 0) (a b : ℝ) :
    a * (c ^ 2)⁻¹ ^ 2 + b * (s * c⁻¹) ^ 4 = (a + b * s ^ 4) * (c ^ 2)⁻¹ ^ 2 := by
  field_simp

end RealRule

end OSR.FractionalPower
