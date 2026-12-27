module

public import OSR.Toolkit.ConstantsToFunctions
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.PredicateCongruence

@[expose] public section

/-!
# A rule for a constant factor holds for every function as the factor

In `∫ u F dx = C(x) ∫ u H dx` RUBI's `u` is any function of `x`.  The rule follows from the
theorem in which `u` is a constant, at every point: the result is linear in the integral, and
integrand and new integrand are both proportional to `u`.  A condition `u ≠ 0` of the theorem for
constants isn't needed for the function: the theorem is used for `u = 1`.

* `hasVariableFactor u e`: `e` is a product with `u` as one of its factors, so it is proportional to `u`;
* `isCombinationOfIntegrals x holes G`: `G` is a combination of the integrals without a term of its
  own;
* `IsFunctionFactorVariant u r r'`: `r'` is the rule `r` with the function `u(x)` in place of `u`;
* `holdsForAllExponentsWithHeads_real_of_constant_factor`, `holdsForAllExponentsWithHeads_complex_of_constant_factor`: `r'` holds if `r` does,
  with branch cuts over ℂ and excluded points too.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `e` is a product with `u` as one of its factors. -/
def hasVariableFactor (u : String) : Expr → Bool
  | .var n => n == u
  | .app1 .neg a => hasVariableFactor u a
  | .app2 .mul a b => (hasVariableFactor u a && withoutVariables [u] b)
      || (withoutVariables [u] a && hasVariableFactor u b)
  | .app2 .div a b => hasVariableFactor u a && withoutVariables [u] b
  | _ => false

/-- `G` is a combination of the integrals `holes`, with factors that may depend on `x`. -/
def isCombinationOfIntegrals (x : String) (holes : List String) : Expr → Bool
  | .var n => n != x && holes.contains n
  | .app1 .neg a => isCombinationOfIntegrals x holes a
  | .app2 .add a b | .app2 .sub a b => isCombinationOfIntegrals x holes a &&
      isCombinationOfIntegrals x holes b
  | .app2 .mul a b => (isCombinationOfIntegrals x holes a && withoutVariables holes b) ||
      (withoutVariables holes a && isCombinationOfIntegrals x holes b)
  | .app2 .div a b => isCombinationOfIntegrals x holes a && withoutVariables holes b
  | _ => false

/-- The condition doesn't have `u` in it. -/
def conditionWithoutVariable (u : String) : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => withoutVariables [u] a && withoutVariables [u] b
  | .int a | .nint a | .rat a | .nrat a | .defined a => withoutVariables [u] a
  | .or c d => conditionWithoutVariable u c && conditionWithoutVariable u d
  | .pred _ _ b a => withoutVariables [u] b && withoutVariables [u] a

/-- The condition is `u ≠ 0`. -/
def isNonzeroCondition (u : String) : Condition → Bool
  | .ne (.var n) (.int 0) => n == u
  | _ => false

section Algebra

variable {α : Type} [Field α] {I : FieldInterpretation α} {P : PowerExtension I} {u : String}

theorem without_variables_singleton {n : String} {e : Expr} : withoutVariables [n] e = true ↔
    n ∉ e.varList := by
  rw [without_variables_iff]
  exact ⟨fun h hn => h n hn (by simp), fun h m hm hu => h (List.mem_singleton.1 hu ▸ hm)⟩

/-- `e` is proportional to the variable `u`, and has a value for all `u` or for none. -/
def Proportional (I : FieldInterpretation α) (P : PowerExtension I) (u : String) (e : Expr) : Prop :=
  ∀ ρ : String → α, evalWithPowers I P ρ e = ρ u * evalWithPowers I P (Function.update ρ u 1) e ∧
    (DefinedWithPowers I P ρ e ↔ DefinedWithPowers I P (Function.update ρ u 1) e)

theorem evalWithPowers_and_definedWithPowers_update {e : Expr} (h : withoutVariables [u] e = true) (ρ : String → α)
    (c : α) :
    evalWithPowers I P ρ e = evalWithPowers I P (Function.update ρ u c) e ∧
      (DefinedWithPowers I P ρ e ↔ DefinedWithPowers I P (Function.update ρ u c) e) := by
  have h' : ∀ n ∈ e.varList, ρ n = Function.update ρ u c n := fun n hn =>
    (Function.update_of_ne (fun h' => without_variables_singleton.1 h (by rwa [← h'])) _ _).symm
  exact ⟨evalWithPowers_congr I P e h', definedWithPowers_congr I P e h'⟩

theorem proportional_of_hasVariableFactor : ∀ {e : Expr}, hasVariableFactor u e = true → Proportional I P u e
  | .var n, h, ρ => by
    obtain rfl : n = u := by simpa [hasVariableFactor] using h
    simp [evalWithPowers, DefinedWithPowers]
  | .app1 .neg a, h, ρ => by
    obtain ⟨h₁, h₂⟩ := proportional_of_hasVariableFactor (e := a) h ρ
    exact ⟨by simp only [evalWithPowers]; rw [h₁]; ring, by simpa only [DefinedWithPowers] using h₂⟩
  | .app2 .mul a b, h, ρ => by
    simp only [hasVariableFactor, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := proportional_of_hasVariableFactor h.1 ρ
      obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) h.2 ρ 1
      exact ⟨by simp only [evalWithPowers]; rw [h₁, h₃]; ring, by simp only [DefinedWithPowers]; rw [h₂, h₄]⟩
    · obtain ⟨h₁, h₂⟩ := proportional_of_hasVariableFactor h.2 ρ
      obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) h.1 ρ 1
      exact ⟨by simp only [evalWithPowers]; rw [h₁, h₃]; ring, by simp only [DefinedWithPowers]; rw [h₂, h₄]⟩
  | .app2 .div a b, h, ρ => by
    simp only [hasVariableFactor, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := proportional_of_hasVariableFactor h.1 ρ
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) h.2 ρ 1
    exact ⟨by simp only [evalWithPowers]; rw [h₁, h₃]; ring, by simp only [DefinedWithPowers]; rw [h₂, h₄, h₃]⟩

theorem Proportional.cut_away {F : Expr} (h : Proportional I P u F) :
    ∀ {es : List Expr}, es.all (withoutVariables [u]) = true → Proportional I P u (undefinedOnBranchCutsOf F es)
  | [], _ => h
  | e :: es, he => fun ρ => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    obtain ⟨h₁, h₂⟩ := h.cut_away he.2 ρ
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) he.1 ρ 1
    refine ⟨by simp only [undefinedOnBranchCutsOf, evalWithPowers, Int.cast_zero, zero_mul, add_zero]; exact h₁, ?_⟩
    simp only [undefinedOnBranchCutsOf, DefinedWithPowers, evalWithPowers, h₂, h₄, h₃]

theorem Proportional.away {F : Expr} (h : Proportional I P u F) :
    ∀ {es : List Expr}, es.all (withoutVariables [u]) = true → Proportional I P u (undefinedAtZerosOf F es)
  | [], _ => h
  | e :: es, he => fun ρ => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    obtain ⟨h₁, h₂⟩ := h.away he.2 ρ
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) he.1 ρ 1
    refine ⟨by simp only [undefinedAtZerosOf, evalWithPowers, Int.cast_zero, zero_div, add_zero]; exact h₁, ?_⟩
    simp only [undefinedAtZerosOf, DefinedWithPowers, h₂, h₄, h₃]

/-- A condition without `u` doesn't depend on the value of `u`. -/
theorem conditionHoldsWithPowers_update_iff (ρ : String → α) (a : α) :
    ∀ {c : Condition}, conditionWithoutVariable u c = true →
      (ConditionHoldsWithPowers I P ρ c ↔ ConditionHoldsWithPowers I P (Function.update ρ u a) c)
  | .or c d, h => by
    simp only [conditionWithoutVariable, Bool.and_eq_true] at h
    exact or_congr (conditionHoldsWithPowers_update_iff ρ a h.1) (conditionHoldsWithPowers_update_iff ρ a h.2)
  | .ne e e', h | .gt e e', h | .eq e e', h | .ge e e', h => by
    simp only [conditionWithoutVariable, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) h.1 ρ a
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) h.2 ρ a
    simp only [ConditionHoldsWithPowers, ← h₁, ← h₂, ← h₃, ← h₄]
  | .int e, h | .nint e, h | .rat e, h | .nrat e, h | .defined e, h => by
    obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_update (I := I) (P := P) (e := e) h ρ a
    simp only [ConditionHoldsWithPowers, ← h₁, ← h₂]
  | .pred s x b e, h => by
    simp only [conditionWithoutVariable, Bool.and_eq_true] at h
    refine conditionHoldsWithPowers_pred_congr (fun n hn => ?_) fun n hn => ?_ <;> rw [Function.update_of_ne]
    · exact fun hu => without_variables_singleton.1 h.1 (hu ▸ hn)
    · exact fun hu => without_variables_singleton.1 h.2 (hu ▸ hn)

/-- For `u = 1` the conditions with `u` hold, if they are `u ≠ 0`. -/
theorem conditionHoldsWithPowers_update_one {cs : List Condition}
    (h : cs.all (fun c => conditionWithoutVariable u c || isNonzeroCondition u c) = true)
        {ρ : String → α}
    (hc : ∀ c ∈ cs.filter (conditionWithoutVariable u), ConditionHoldsWithPowers I P ρ c) :
    ∀ c ∈ cs, ConditionHoldsWithPowers I P (Function.update ρ u 1) c := fun c hm => by
  by_cases hw : conditionWithoutVariable u c = true
  · exact (conditionHoldsWithPowers_update_iff ρ 1 hw).1 (hc c (List.mem_filter.2 ⟨hm, hw⟩))
  · have := List.all_eq_true.1 h c hm
    simp only [Bool.or_eq_true] at this
    have hn := this.resolve_left hw
    unfold isNonzeroCondition at hn
    split at hn
    · obtain rfl : _ = u := by simpa using hn
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · simp at hn

end Algebra

section Statement

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {u x : String}

/-- A homogeneous combination has a value for all integrals or for none, and is additive and
homogeneous in them. -/
theorem definedWithPowers_and_evalWithPowers_add_mul_integrals {holes : List String} (env : String → 𝕜)
    (Φ Ψ : String → 𝕜 → 𝕜) (c v : 𝕜) :
    ∀ {G : Expr}, isCombinationOfIntegrals x holes G = true →
      (DefinedWithPowers I P (assignmentWithIntegralValues env holes Φ x v) G ↔
        DefinedWithPowers I P (assignmentWithIntegralValues env holes (fun h w => Φ h w + c * Ψ h w) x v) G) ∧
      evalWithPowers I P (assignmentWithIntegralValues env holes Φ x v) G =
        evalWithPowers I P (assignmentWithIntegralValues env holes (fun h w => Φ h w + c * Ψ h w) x v) G -
          c * evalWithPowers I P (assignmentWithIntegralValues env holes Ψ x v) G := by
  have K : ∀ {e : Expr}, withoutVariables holes e = true → ∀ Φ₁ Φ₂ : String → 𝕜 → 𝕜,
      evalWithPowers I P (assignmentWithIntegralValues env holes Φ₁ x v) e = evalWithPowers I P (assignmentWithIntegralValues env holes Φ₂ x v) e ∧
        (DefinedWithPowers I P (assignmentWithIntegralValues env holes Φ₁ x v) e ↔ DefinedWithPowers I P (assignmentWithIntegralValues env holes Φ₂ x v) e) :=
    fun {e} he Φ₁ Φ₂ => by
      have h : ∀ n ∈ e.varList, assignmentWithIntegralValues env holes Φ₁ x v n = assignmentWithIntegralValues env holes Φ₂ x v n :=
        fun n hn => by simp [assignmentWithIntegralValues, Function.update_apply, without_variables_iff.1 he n hn]
      exact ⟨evalWithPowers_congr I P e h, definedWithPowers_congr I P e h⟩
  intro G
  induction G with
  | var n =>
    intro h
    simp only [isCombinationOfIntegrals, Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem,
      decide_eq_true_eq] at h
    simp [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, Function.update_of_ne h.1, h.2]
  | app1 o a ih =>
    intro h
    cases o with
    | neg =>
      obtain ⟨h₁, h₂⟩ := ih h
      exact ⟨by simpa only [DefinedWithPowers] using h₁, by simp only [evalWithPowers]; rw [h₂]; ring⟩
    | _ => simp [isCombinationOfIntegrals] at h
  | app2 o a b iha ihb =>
    intro h
    cases o with
    | add | sub =>
      simp only [isCombinationOfIntegrals, Bool.and_eq_true] at h
      obtain ⟨h₁, h₂⟩ := iha h.1
      obtain ⟨h₃, h₄⟩ := ihb h.2
      exact ⟨by simp only [DefinedWithPowers]; rw [h₁, h₃], by simp only [evalWithPowers]; rw [h₂, h₄]; ring⟩
    | mul =>
      simp only [isCombinationOfIntegrals, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · obtain ⟨h₁, h₂⟩ := iha h.1
        obtain ⟨h₃, h₄⟩ := K h.2 Φ (fun h w => Φ h w + c * Ψ h w)
        obtain ⟨h₅, -⟩ := K h.2 Ψ (fun h w => Φ h w + c * Ψ h w)
        exact ⟨by simp only [DefinedWithPowers]; rw [h₁, h₄], by simp only [evalWithPowers]; rw [h₂, h₃, h₅]; ring⟩
      · obtain ⟨h₁, h₂⟩ := ihb h.2
        obtain ⟨h₃, h₄⟩ := K h.1 Φ (fun h w => Φ h w + c * Ψ h w)
        obtain ⟨h₅, -⟩ := K h.1 Ψ (fun h w => Φ h w + c * Ψ h w)
        exact ⟨by simp only [DefinedWithPowers]; rw [h₁, h₄], by simp only [evalWithPowers]; rw [h₂, h₃, h₅]; ring⟩
    | div =>
      simp only [isCombinationOfIntegrals, Bool.and_eq_true] at h
      obtain ⟨h₁, h₂⟩ := iha h.1
      obtain ⟨h₃, h₄⟩ := K h.2 Φ (fun h w => Φ h w + c * Ψ h w)
      obtain ⟨h₅, -⟩ := K h.2 Ψ (fun h w => Φ h w + c * Ψ h w)
      exact ⟨by simp only [DefinedWithPowers]; rw [h₁, h₄, h₃], by simp only [evalWithPowers]; rw [h₂, h₃, h₅]; ring⟩
    | root => simp [isCombinationOfIntegrals] at h
  | _ => intro h; simp [isCombinationOfIntegrals] at h

/-- `F'` is the integrand `F` with a function of `x` in place of the factor `u`. -/
def IsFunctionTimes (I : FieldInterpretation 𝕜) (P : PowerExtension I) (u x : String) (F F' : Expr) : Prop :=
  ∀ env : String → 𝕜, ∀ v : 𝕜,
    (DefinedWithPowers I P (Function.update env x v) F' ↔
      DefinedWithPowers I P (Function.update (Function.update env u 1) x v) F ∧ I.ext.fnDefined u [v]) ∧
    evalWithPowers I P (Function.update env x v) F' =
      I.ext.fn u [v] * evalWithPowers I P (Function.update (Function.update env u 1) x v) F

theorem mem_varList_of_hasVariableFactor : ∀ {e : Expr}, hasVariableFactor u e = true → u ∈ e.varList
  | .var n, h => by
    obtain rfl : n = u := by simpa [hasVariableFactor] using h
    simp [Expr.varList]
  | .app1 .neg a, h => mem_varList_of_hasVariableFactor (e := a) h
  | .app2 .mul a b, h => by
    simp only [hasVariableFactor, Bool.or_eq_true, Bool.and_eq_true] at h
    exact List.mem_append.2 (h.imp (fun h => mem_varList_of_hasVariableFactor h.1) fun h =>
        mem_varList_of_hasVariableFactor h.2)
  | .app2 .div a b, h => by
    simp only [hasVariableFactor, Bool.and_eq_true] at h
    exact List.mem_append.2 (.inl (mem_varList_of_hasVariableFactor h.1))

theorem is_function_times_with_functions {F : Expr} (hux : u ≠ x) (h : hasVariableFactor u F = true)
    (hb : bindersWithoutVariables [u] F = true) : IsFunctionTimes I P u x F
        (F.withFunctions [u] x) := by
  intro env v
  have hx : x ∉ [u] := by simpa using hux.symm
  have hE := (evalWithPowers_with_functions (I := I) (P := P) (us := [u]) (x := x)
    (Function.update env x v) F hb).1
  have hD := (definedWithPowers_with_functions (I := I) (P := P) (us := [u]) (x := x)
    (Function.update env x v) F hb).1
  rw [with_function_values_at_update hx] at hE hD
  have h1 : Function.update (Function.update (withFunctionValuesAt I [u] v env) x v) u 1 =
      Function.update (Function.update env u 1) x v := by
    funext n
    by_cases hn : n = u
    · subst hn; simp [Function.update_of_ne hux]
    · by_cases hn' : n = x
      · subst hn'; simp [Function.update_of_ne hn]
      · simp [Function.update_of_ne hn, Function.update_of_ne hn', withFunctionValuesAt, hn]
  have h2 : Function.update (withFunctionValuesAt I [u] v env) x v u = I.ext.fn u [v] := by
    simp [Function.update_of_ne hux, withFunctionValuesAt]
  obtain ⟨h₁, h₂⟩ := proportional_of_hasVariableFactor (I := I) (P := P) h
    (Function.update (withFunctionValuesAt I [u] v env) x v)
  rw [h1, h2] at h₁
  rw [h1] at h₂
  refine ⟨?_, hE.trans h₁⟩
  rw [hD, h₂]
  simp only [FunctionsDefined, List.mem_singleton, Function.update_self]
  exact and_congr_right fun _ => ⟨fun h' => h' u (mem_varList_of_hasVariableFactor h) rfl, fun h' n _ hn =>
      hn ▸ h'⟩

/-- The values of the expressions left out don't depend on `u`. -/
theorem evalWithPowers_and_definedWithPowers_update_comm {e : Expr} (hux : u ≠ x) (h : withoutVariables [u] e = true)
    (env : String → 𝕜) (v : 𝕜) :
    evalWithPowers I P (Function.update env x v) e =
        evalWithPowers I P (Function.update (Function.update env u 1) x v) e ∧
      (DefinedWithPowers I P (Function.update env x v) e ↔
        DefinedWithPowers I P (Function.update (Function.update env u 1) x v) e) := by
  rw [Function.update_comm hux]
  exact evalWithPowers_and_definedWithPowers_update h _ 1

theorem IsFunctionTimes.cut_away {F F' : Expr} (hux : u ≠ x) (h : IsFunctionTimes I P u x F F') :
    ∀ {es : List Expr}, es.all (withoutVariables [u]) = true →
      IsFunctionTimes I P u x (undefinedOnBranchCutsOf F es) (undefinedOnBranchCutsOf F' es)
  | [], _ => h
  | e :: es, he => fun env v => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    obtain ⟨h₁, h₂⟩ := h.cut_away hux he.2 env v
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update_comm (I := I) (P := P) hux he.1 env v
    refine ⟨?_, by simp only [undefinedOnBranchCutsOf, evalWithPowers, Int.cast_zero, zero_mul, add_zero]; exact h₂⟩
    simp only [undefinedOnBranchCutsOf, DefinedWithPowers, evalWithPowers, h₁, h₄, h₃]
    exact and_right_comm

theorem IsFunctionTimes.away {F F' : Expr} (hux : u ≠ x) (h : IsFunctionTimes I P u x F F') :
    ∀ {es : List Expr}, es.all (withoutVariables [u]) = true →
      IsFunctionTimes I P u x (undefinedAtZerosOf F es) (undefinedAtZerosOf F' es)
  | [], _ => h
  | e :: es, he => fun env v => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    obtain ⟨h₁, h₂⟩ := h.away hux he.2 env v
    obtain ⟨h₃, h₄⟩ := evalWithPowers_and_definedWithPowers_update_comm (I := I) (P := P) hux he.1 env v
    refine ⟨?_, by simp only [undefinedAtZerosOf, evalWithPowers, Int.cast_zero, zero_div, add_zero]; exact h₂⟩
    simp only [undefinedAtZerosOf, DefinedWithPowers, h₁, h₄, h₃]
    exact and_right_comm

/-- A value for each name of the list. -/
theorem exists_forall_mem_eq (val : Expr → 𝕜) : ∀ {l : List (String × Expr)}, (l.map (·.1)).Nodup →
    ∃ d : String → 𝕜, ∀ i ∈ l, d i.1 = val i.2
  | [], _ => ⟨fun _ => 0, by simp⟩
  | i :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨d, hd⟩ := exists_forall_mem_eq val h.2
    refine ⟨Function.update d i.1 (val i.2), fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · rw [Function.update_of_ne fun h' => h.1 (by rw [← h']; exact List.mem_map_of_mem hj), hd j hj]

/-- **From a constant factor to a function as the factor.** -/
theorem reductionHoldsForAllExponents_of_constant_factor {cs : List Condition} {F F' G : Expr}
    {ints : List (String × Expr)}
    (hF : IsFunctionTimes I P u x F F') (hux : u ≠ x)
    (hn : (ints.map (·.1)).Nodup)
    (hi : ∀ i ∈ ints, hasVariableFactor u i.2 = true ∧ bindersWithoutVariables [u] i.2 = true)
    (hG : isCombinationOfIntegrals x (ints.map (·.1)) G = true) (hu : withoutVariables [u] G = true)
    (hc : cs.all (fun c => conditionWithoutVariable u c || isNonzeroCondition u c) = true)
    (h : ReductionHoldsForAllExponents I P x cs F G ints) :
    ReductionHoldsForAllExponents I P x (cs.filter (conditionWithoutVariable u)) F' G
      (ints.map fun i => (i.1, i.2.withFunctions [u] x)) := by
  intro env hcs t ht
  obtain ⟨h₁, h₂⟩ := h (Function.update env u 1) (conditionHoldsWithPowers_update_one hc hcs) t
    (ht.mono fun v hv => ((hF env v).1.1 hv).1)
  have hH := fun i (hm : i ∈ ints) =>
    is_function_times_with_functions (I := I) (P := P) hux (hi i hm).1 (hi i hm).2 env
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨i, hm, rfl⟩ := List.mem_map.1 hi'
    filter_upwards [h₁ i hm, ht] with v hv hv'
    exact (hH i hm v).1.2 ⟨hv, ((hF env v).1.1 hv').2⟩
  · have hm : (ints.map fun i => (i.1, i.2.withFunctions [u] x)).map (·.1) = ints.map (·.1) := by
      simp [Function.comp_def]
    rw [hm]
    have hE : ∀ (Ψ : String → 𝕜 → 𝕜) v, ∀ n ∈ G.varList, assignmentWithIntegralValues env (ints.map (·.1)) Ψ x v n =
        assignmentWithIntegralValues (Function.update env u 1) (ints.map (·.1)) Ψ x v n := fun Ψ v n hn => by
      have : n ≠ u := fun h' => without_variables_singleton.1 hu (by rwa [← h'])
      simp [assignmentWithIntegralValues, Function.update_apply, this]
    set c : 𝕜 := I.ext.fn u [t]
    obtain ⟨d, hd⟩ := exists_forall_mem_eq (fun H =>
      evalWithPowers I P (Function.update (Function.update env u 1) x t) H) hn
    have hdΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1) (c * d i.1) t := fun i hi' => by
      have := hΦ _ (List.mem_map_of_mem hi')
      rwa [(hH i hi' t).2, ← hd i hi'] at this
    have hlin : ∀ (a : 𝕜) n, HasDerivAt (fun v => a * (d n * v)) (a * d n) t := fun a n => by
      simpa using ((hasDerivAt_id t).const_mul (d n)).const_mul a
    -- with `(1 - c) d v` added, the integrals have the derivatives of the new integrands
    -- for `u = 1`
    obtain ⟨h₃, h₄⟩ := h₂ (fun n v => Φ n v + (1 - c) * (d n * v)) fun i hi' => by
      rw [← hd i hi']
      exact ((hdΦ i hi').add (hlin (1 - c) i.1)).congr_deriv (by ring)
    obtain ⟨-, h₅⟩ := h₂ (fun n v => d n * v) fun i hi' => by
      rw [← hd i hi']
      simpa using hlin 1 i.1
    have hL := fun v => definedWithPowers_and_evalWithPowers_add_mul_integrals (I := I) (P := P)
        (Function.update env u 1) Φ
      (fun n v => d n * v) (1 - c) v hG
    refine ⟨h₃.mono fun v hv => (definedWithPowers_congr I P G (hE Φ v)).2 ((hL v).1.2 hv), ?_⟩
    rw [(hF env t).2]
    refine ((h₄.sub (h₅.const_mul (1 - c))).congr_deriv (by ring)).congr_of_eventuallyEq
      (.of_forall fun v => ?_)
    exact (evalWithPowers_congr I P G (hE Φ v)).trans (hL v).2

/-- The points that a branch cut leaves out are still thin with a function as the factor. -/
theorem cut_thin_of_constant_factor {cs : List Condition} {F F' : Expr} {es : List Expr}
    (hF : IsFunctionTimes I P u x F F') (hux : u ≠ x) (he : es.all (withoutVariables [u]) = true)
    (hc : cs.all (fun c => conditionWithoutVariable u c || isNonzeroCondition u c) = true)
    (h : BranchCutsAreThin I P x cs F es) : BranchCutsAreThin I P x (cs.filter (conditionWithoutVariable u)) F' es := by
  intro env hcs t ht
  refine ((h (Function.update env u 1) (conditionHoldsWithPowers_update_one hc hcs) t
    (ht.mono fun v hv => ((hF env v).1.1 hv).1)).and_eventually ht.eventually_nhds).mono
      fun s hs => ?_
  filter_upwards [hs.1, hs.2] with v hv hv'
  exact ((hF.cut_away hux he) env v).1.2 ⟨hv, ((hF env v).1.1 hv').2⟩

/-- The excluded points are still isolated with a function as the factor. -/
theorem excluded_points_isolated_of_constant_factor {cs : List Condition} {F F' : Expr} {es : List Expr}
    (hF : IsFunctionTimes I P u x F F') (hux : u ≠ x) (he : es.all (withoutVariables [u]) = true)
    (hc : cs.all (fun c => conditionWithoutVariable u c || isNonzeroCondition u c) = true)
    (h : ExcludedPointsAreIsolatedForAllExponents I P x cs F es) :
    ExcludedPointsAreIsolatedForAllExponents I P x (cs.filter (conditionWithoutVariable u)) F' es := by
  intro env hcs t ht e hm
  refine (h (Function.update env u 1) (conditionHoldsWithPowers_update_one hc hcs) t
    (ht.mono fun v hv => ((hF env v).1.1 hv).1) e hm).mono fun v hv => ?_
  obtain ⟨h₁, h₂⟩ := evalWithPowers_and_definedWithPowers_update_comm (I := I) (P := P) hux
      (List.all_eq_true.1 he e hm) env v
  rwa [h₁, h₂]

end Statement

section Rules

variable {u : String} {r r' : CalculusRule} {hs : List HeadSemantics}

/-- What has to be checked about a rule with the constant factor `u`. -/
def constantFactorReplaceable (u : String) (r : CalculusRule) : Bool :=
  decide (r.shape = .antiderivRec) && decide (u ≠ r.x) && hasVariableFactor u r.body &&
    bindersWithoutVariables [u] r.body && decide (r.integrals.map (·.1)).Nodup &&
    r.integrals.all (fun i => hasVariableFactor u i.2 && bindersWithoutVariables [u] i.2) &&
    isCombinationOfIntegrals r.x (r.integrals.map (·.1)) r.result &&
    withoutVariables [u] r.result &&
    r.conditions.all (fun c => conditionWithoutVariable u c || isNonzeroCondition u c) &&
    (r.excluded ++ r.offCutComplex).all (withoutVariables [u]) && r.offCutReal.isEmpty

/-- `r'` is the rule `r` with the function `u(x)` in place of the constant factor `u`, and without
a condition `u ≠ 0`. -/
structure IsFunctionFactorVariant (u : String) (r r' : CalculusRule) : Prop where
  shape : r'.shape = r.shape := by rfl
  x : r'.x = r.x := by rfl
  body : r'.body = r.body.withFunctions [u] r.x := by rfl
  result : r'.result = r.result := by rfl
  integrals : r'.integrals = r.integrals.map fun i => (i.1, i.2.withFunctions [u] r.x) := by rfl
  conditions : r'.conditions = r.conditions.filter (conditionWithoutVariable u) := by rfl
  excluded : r'.excluded = r.excluded := by rfl
  offCutReal : r'.offCutReal = r.offCutReal := by rfl
  offCutComplex : r'.offCutComplex = r.offCutComplex := by rfl

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem holdsAwayFromExcludedPointsWithPowers_of_constant_factor (hr : constantFactorReplaceable u r = true)
    (hv : IsFunctionFactorVariant u r r')
    {F F' : Expr} (hF : IsFunctionTimes I P u r.x F F')
    (h : { r with body := F }.HoldsAwayFromExcludedPointsWithPowers I P) : { r' with body := F' }.HoldsAwayFromExcludedPointsWithPowers I P := by
  simp only [constantFactorReplaceable, Bool.and_eq_true, decide_eq_true_eq, List.all_append,
      List.all_eq_true]
    at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hux⟩, -⟩, -⟩, hn⟩, hi⟩, hG⟩, hu⟩, hc⟩, he, -⟩, -⟩ := hr
  have hc' := List.all_eq_true.2 hc
  have he' := List.all_eq_true.2 he
  have key : ∀ {F F' : Expr}, IsFunctionTimes I P u r.x F F' →
      { r with body := F }.HoldsForIntegrandWithPowers I P F → { r' with body := F' }.HoldsForIntegrandWithPowers I P F' :=
    fun hF h => by
      simp only [CalculusRule.HoldsForIntegrandWithPowers, hs] at h
      simp only [CalculusRule.HoldsForIntegrandWithPowers, hv.shape, hs, hv.x, hv.conditions, hv.result, hv.integrals]
      exact reductionHoldsForAllExponents_of_constant_factor hF hux hn hi hG hu hc' h
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers at h ⊢
  simp only [hv.excluded]
  rcases hx : r.excluded with _ | ⟨e, es⟩
  · simp only [hx] at h
    exact key hF h
  · simp only [hx] at h ⊢
    rw [hx] at he'
    refine ⟨?_, key (hF.away hux he') h.2⟩
    simp only [hv.x, hv.conditions]
    exact excluded_points_isolated_of_constant_factor hF hux he' hc' h.1

theorem is_function_times_body (hr : constantFactorReplaceable u r = true)
    (hv : IsFunctionFactorVariant u r r') :
    IsFunctionTimes I P u r.x r.body r'.body := by
  simp only [constantFactorReplaceable, Bool.and_eq_true, decide_eq_true_eq] at hr
  rw [hv.body]
  exact is_function_times_with_functions hr.1.1.1.1.1.1.1.1.1.2 hr.1.1.1.1.1.1.1.1.2 hr.1.1.1.1.1.1.1.2

/-- **A rule with a constant factor over ℝ gives the rule for every function as the factor.** -/
theorem holdsForAllExponentsWithHeads_real_of_constant_factor (hr : constantFactorReplaceable u r = true)
    (hv : IsFunctionFactorVariant u r r')
    (h : r.HoldsForAllExponentsWithHeads hs .real) : r'.HoldsForAllExponentsWithHeads hs .real := by
  refine ⟨h.1, fun E hE => ?_⟩
  have hR : r.offCutReal = [] := by
    simp only [constantFactorReplaceable, Bool.and_eq_true, List.isEmpty_iff] at hr
    exact hr.2
  have h' := h.2 E hE
  rw [hR] at h'
  rw [hv.offCutReal, hR]
  exact holdsAwayFromExcludedPointsWithPowers_of_constant_factor hr hv (is_function_times_body hr hv) h'

/-- **A rule with a constant factor over ℂ gives the rule for every function as the factor.** -/
theorem holdsForAllExponentsWithHeads_complex_of_constant_factor (hr : constantFactorReplaceable u r = true)
    (hv : IsFunctionFactorVariant u r r')
    (h : r.HoldsForAllExponentsWithHeads hs .complex) : r'.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  have hF := is_function_times_body (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E)
      hr hv
  have h' := h.2 E hE
  rw [hv.offCutComplex]
  have hr' := hr
  simp only [constantFactorReplaceable, Bool.and_eq_true, decide_eq_true_eq, List.all_append] at hr'
  obtain ⟨⟨⟨⟨-, hux⟩, -⟩, -⟩, -⟩ := hr'.1.1.1.1.1.1
  have hc := hr'.1.1.2
  have he := hr'.1.2.2
  rcases hx : r.offCutComplex with _ | ⟨e, es⟩
  · rw [hx] at h'
    exact holdsAwayFromExcludedPointsWithPowers_of_constant_factor hr hv hF h'
  · rw [hx] at h' he
    refine ⟨?_, holdsAwayFromExcludedPointsWithPowers_of_constant_factor hr hv (hF.cut_away hux he) h'.2⟩
    rw [hv.x, hv.conditions]
    exact cut_thin_of_constant_factor hF hux he hc h'.1

end Rules

end OSR.Toolkit
