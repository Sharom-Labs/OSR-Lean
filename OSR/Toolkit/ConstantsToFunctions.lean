module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# From a constant to a function of `x`

Many of RUBI's rules carry a factor `u` that may be any function of `x`:
`∫ u (a + b x^n)^p dx = ∫ u a^p dx` for `b = 0`.  A theorem in which `u` is a constant says much
less, but it implies the rule for every function `u(x)`.  The statement of a rule is about one
point `t` at a time: its integrals `Φ` are arbitrary functions with the derivative `H(t)` at `t`.
So the theorem for the constant `u(t)` gives the result for the function `u` at `t`.

What remains is that the integrand with the constant `u(t)` has a value near `t`.  This holds if no
part of the integrand that may lack a value (a power, a logarithm, a denominator, …) has both `x`
and one of the functions in it (`definednessSeparates`).

* `Expr.withFunctions us x e`: `e` with `u(x)` for each variable `u` of `us`;
* `reductionHoldsForAllExponents_with_functions`: the theorem for the functions from the theorem for constants;

`OSR.Toolkit.ArbitraryFunctions` has the same for the statement of a rule.
-/

namespace OSR

/-- `e` with the function `u(x)` in place of each variable `u` of `us` (not inside binders). -/
def Expr.withFunctions (us : List String) (x : String) : Expr → Expr
  | .var n => if n ∈ us then .fn n (.cons (.var x) .nil) else .var n
  | .int z => .int z
  | .const c => .const c
  | .app1 o a => .app1 o (a.withFunctions us x)
  | .app2 o a b => .app2 o (a.withFunctions us x) (b.withFunctions us x)
  | .pow a b => .pow (a.withFunctions us x) (b.withFunctions us x)
  | .nil => .nil
  | .cons a r => .cons (a.withFunctions us x) (r.withFunctions us x)
  | .head s a => .head s (a.withFunctions us x)
  | .fn f a => .fn f (a.withFunctions us x)
  | .bind s y b a => .bind s y b a

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- None of the variables `us` is in `e`. -/
def withoutVariables (us : List String) (e : Expr) : Bool := e.varList.all fun n => !us.contains n

/-- No binder in `e` has a variable of `us` in it. -/
def bindersWithoutVariables (us : List String) : Expr → Bool
  | .app1 _ a | .head _ a | .fn _ a => bindersWithoutVariables us a
  | .app2 _ a b | .pow a b | .cons a b => bindersWithoutVariables us a &&
      bindersWithoutVariables us b
  | .bind s y b a => withoutVariables us (.bind s y b a)
  | _ => true

/-- `e` has no variable of `us`, or it does not have `x`. -/
def withoutFunctionsOrVariable (us : List String) (x : String) (e : Expr) : Bool :=
  withoutVariables us e || withoutVariables [x] e

/-- No part of `e` that may lack a value has both `x` and a variable of `us` in it. -/
def definednessSeparates (us : List String) (x : String) : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 .neg a | .app1 .sin a | .app1 .cos a | .app1 .exp a => definednessSeparates us x a
  | .app1 o a => withoutFunctionsOrVariable us x (.app1 o a)
  | .app2 .add a b | .app2 .sub a b | .app2 .mul a b => definednessSeparates us x a &&
      definednessSeparates us x b
  | .app2 .div a b => definednessSeparates us x a && withoutFunctionsOrVariable us x b
  | .app2 .root a b => withoutFunctionsOrVariable us x (.app2 .root a b)
  | e => withoutFunctionsOrVariable us x e

section Reading

variable {α : Type} [Field α] {I : FieldInterpretation α} {P : PowerExtension I} {us : List String} {x : String}

/-- The assignment `env` with the values at `s` of the functions `us`. -/
def withFunctionValuesAt (I : FieldInterpretation α) (us : List String) (s : α) (env : String → α) :
    String → α :=
  fun n => if n ∈ us then I.ext.fn n [s] else env n

theorem without_variables_iff {e : Expr} :
    withoutVariables us e = true ↔ ∀ n ∈ e.varList, n ∉ us := by
  simp [withoutVariables]

theorem closed_with_functions (e : Expr) : (e.withFunctions us x).closed = e.closed := by
  induction e with
  | var n => simp only [Expr.withFunctions]; split <;> rfl
  | app1 o a ih => exact ih
  | app2 o a b iha ihb => simp only [Expr.withFunctions, Expr.closed, iha, ihb]
  | pow a b iha ihb => simp only [Expr.withFunctions, Expr.closed, iha, ihb]
  | _ => rfl

/-- `e` with functions has the value of `e` at the values of the functions. -/
theorem evalWithPowers_with_functions (ρ : String → α) (e : Expr) (hb : bindersWithoutVariables us e = true) :
    evalWithPowers I P ρ (e.withFunctions us x) = evalWithPowers I P (withFunctionValuesAt I us (ρ x) ρ) e ∧
      evalArgumentsWithPowers I P ρ (e.withFunctions us x) =
        evalArgumentsWithPowers I P (withFunctionValuesAt I us (ρ x) ρ) e := by
  induction e with
  | var n =>
    by_cases h : n ∈ us
    · simp [Expr.withFunctions, h, evalWithPowers, evalArgumentsWithPowers, withFunctionValuesAt]
    · simp [Expr.withFunctions, h, evalWithPowers, evalArgumentsWithPowers, withFunctionValuesAt]
  | int z => exact ⟨rfl, rfl⟩
  | const c => cases c; exact ⟨rfl, rfl⟩
  | app1 o a ih =>
    have h := (ih hb).1
    refine ⟨?_, rfl⟩
    cases o <;> simp only [Expr.withFunctions, evalWithPowers, h]
  | app2 o a b iha ihb =>
    simp only [bindersWithoutVariables, Bool.and_eq_true] at hb
    have h₁ := (iha hb.1).1
    have h₂ := (ihb hb.2).1
    refine ⟨?_, rfl⟩
    cases o <;> simp only [Expr.withFunctions, evalWithPowers, h₁, h₂]
  | pow a b iha ihb =>
    simp only [bindersWithoutVariables, Bool.and_eq_true] at hb
    exact ⟨by simp only [Expr.withFunctions, evalWithPowers, (iha hb.1).1, (ihb hb.2).1], rfl⟩
  | nil => exact ⟨rfl, rfl⟩
  | cons a b iha ihb =>
    simp only [bindersWithoutVariables, Bool.and_eq_true] at hb
    exact ⟨rfl, by simp only [Expr.withFunctions, evalArgumentsWithPowers, (iha hb.1).1, (ihb hb.2).2]⟩
  | head s a ih => exact ⟨by simp only [Expr.withFunctions, evalWithPowers, (ih hb).2], rfl⟩
  | fn s a ih => exact ⟨by simp only [Expr.withFunctions, evalWithPowers, (ih hb).2], rfl⟩
  | bind s y b a _ _ =>
    have h := evalWithPowers_and_definedWithPowers_congr I P (.bind s y b a) (ρ := ρ) (ρ' := withFunctionValuesAt I us (ρ x) ρ)
      fun n hn => by simp [withFunctionValuesAt, without_variables_iff.1 hb n hn]
    exact h.1

/-- The functions `us` that are in `e` have a value at `v`. -/
def FunctionsDefined (I : FieldInterpretation α) (us : List String) (v : α) (e : Expr) : Prop :=
  ∀ n ∈ e.varList, n ∈ us → I.ext.fnDefined n [v]

theorem and_iff_and_and_of_iff {A B C D E F : Prop} (h₁ : A ↔ B ∧ C) (h₂ : D ↔ E ∧ F) :
    A ∧ D ↔ (B ∧ E) ∧ C ∧ F := by
  rw [h₁, h₂, and_and_and_comm]

theorem and_and_iff_of_iff {A B C D E F G : Prop} (h₁ : A ↔ B ∧ C) (h₂ : D ↔ E ∧ F) :
    A ∧ D ∧ G ↔ (B ∧ E ∧ G) ∧ C ∧ F := by
  rw [h₁, h₂]; tauto

theorem and_right_iff_of_iff {A B C G : Prop} (h : A ↔ B ∧ C) : A ∧ G ↔ (B ∧ G) ∧ C := by
  rw [h, and_right_comm]

theorem functions_defined_append {v : α} {e a b : Expr} (h : e.varList = a.varList ++ b.varList) :
    FunctionsDefined I us v e ↔ FunctionsDefined I us v a ∧ FunctionsDefined I us v b := by
  simp only [FunctionsDefined, h, List.mem_append, or_imp, forall_and]

/-- `e` with functions is defined where `e` is defined at the values of the functions, and the
functions are defined. -/
theorem definedWithPowers_with_functions (ρ : String → α) (e : Expr)
    (hb : bindersWithoutVariables us e = true) :
    (DefinedWithPowers I P ρ (e.withFunctions us x) ↔ DefinedWithPowers I P (withFunctionValuesAt I us (ρ x) ρ) e ∧
      FunctionsDefined I us (ρ x) e) ∧
    (DefinedArgumentsWithPowers I P ρ (e.withFunctions us x) ↔ DefinedArgumentsWithPowers I P
        (withFunctionValuesAt I us (ρ x) ρ) e ∧
      FunctionsDefined I us (ρ x) e) := by
  have V := fun e hb => evalWithPowers_with_functions (I := I) (P := P) (us := us) (x := x) ρ e hb
  have no : ∀ {A B C : Prop}, ¬A → ¬B → (A ↔ B ∧ C) := fun h h' =>
    ⟨fun a => (h a).elim, fun b => (h' b.1).elim⟩
  have simple : ∀ {A B : Prop} {e : Expr}, (A ↔ B) → e.varList = [] →
      (A ↔ B ∧ FunctionsDefined I us (ρ x) e) := fun h he =>
    ⟨fun a => ⟨h.1 a, by simp [FunctionsDefined, he]⟩, fun b => h.2 b.1⟩
  induction e with
  | var n =>
    by_cases h : n ∈ us
    · simp [Expr.withFunctions, h, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.varList,
        FunctionsDefined]
    · simp [Expr.withFunctions, h, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, FunctionsDefined]
  | int z => exact ⟨simple Iff.rfl rfl, no id id⟩
  | const c => exact ⟨simple Iff.rfl rfl, no id id⟩
  | app1 o a ih =>
    have h := (ih hb).1
    have hv := (V a hb).1
    refine ⟨?_, no id id⟩
    cases o with
    | neg | sin | cos | exp => exact h
    | _ => simp only [Expr.withFunctions, DefinedWithPowers, hv]; exact and_right_iff_of_iff h
  | app2 o a b iha ihb =>
    simp only [bindersWithoutVariables, Bool.and_eq_true] at hb
    have h₁ := (iha hb.1).1
    have h₂ := (ihb hb.2).1
    have h₃ := (V a hb.1).1
    have h₄ := (V b hb.2).1
    refine ⟨?_, no id id⟩
    rw [functions_defined_append (a := a) (b := b) rfl]
    cases o with
    | add | sub | mul =>
      simp only [Expr.withFunctions, DefinedWithPowers]; exact and_iff_and_and_of_iff h₁ h₂
    | div => simp only [Expr.withFunctions, DefinedWithPowers, h₄]; exact and_and_iff_of_iff h₁ h₂
    | root => simp only [Expr.withFunctions, DefinedWithPowers, h₃, h₄]; exact and_and_iff_of_iff h₁ h₂
  | pow a b iha ihb =>
    simp only [bindersWithoutVariables, Bool.and_eq_true] at hb
    refine ⟨?_, no id id⟩
    rw [functions_defined_append (a := a) (b := b) rfl]
    simp only [Expr.withFunctions, DefinedWithPowers, (V a hb.1).1, (V b hb.2).1, closed_with_functions]
    exact and_and_iff_of_iff (iha hb.1).1 (ihb hb.2).1
  | nil => exact ⟨no id id, simple Iff.rfl rfl⟩
  | cons a b iha ihb =>
    simp only [bindersWithoutVariables, Bool.and_eq_true] at hb
    refine ⟨no id id, ?_⟩
    rw [functions_defined_append (a := a) (b := b) rfl]
    exact and_iff_and_and_of_iff (iha hb.1).1 (ihb hb.2).2
  | head s a ih =>
    refine ⟨?_, no id id⟩
    simp only [Expr.withFunctions, DefinedWithPowers, (V a hb).2]
    exact and_right_iff_of_iff (ih hb).2
  | fn s a ih =>
    refine ⟨?_, no id id⟩
    simp only [Expr.withFunctions, DefinedWithPowers, (V a hb).2]
    exact and_right_iff_of_iff (ih hb).2
  | bind s y b a _ _ =>
    have hw := without_variables_iff.1 hb
    have h := evalWithPowers_and_definedWithPowers_congr I P (.bind s y b a) (ρ := ρ) (ρ' := withFunctionValuesAt I us (ρ x) ρ)
      fun n hn => by simp [withFunctionValuesAt, hw n hn]
    exact ⟨h.2.1.trans ⟨fun h' => ⟨h', fun n hn hu => (hw n hn hu).elim⟩, And.left⟩,
      h.2.2.trans ⟨fun h' => ⟨h', fun n hn hu => (hw n hn hu).elim⟩, And.left⟩⟩

/-- An expression without a mixed part is defined at the values `ρ₃` of its variables, if it is
defined at values `ρ₁` that agree for all variables but `us`, and at values `ρ₂` that agree for all
but `x`. -/
theorem definedWithPowers_of_definedness_separates {ρ₁ ρ₂ ρ₃ : String → α} (h₁ : ∀ n ∉ us, ρ₁ n = ρ₃ n)
    (h₂ : ∀ n ≠ x, ρ₂ n = ρ₃ n) (e : Expr) (hm : definednessSeparates us x e = true)
    (d₁ : DefinedWithPowers I P ρ₁ e) (d₂ : DefinedWithPowers I P ρ₂ e) : DefinedWithPowers I P ρ₃ e := by
  have pc : ∀ e, withoutFunctionsOrVariable us x e = true →
      (evalWithPowers I P ρ₁ e = evalWithPowers I P ρ₃ e ∧ (DefinedWithPowers I P ρ₁ e ↔ DefinedWithPowers I P ρ₃ e)) ∨
        (evalWithPowers I P ρ₂ e = evalWithPowers I P ρ₃ e ∧ (DefinedWithPowers I P ρ₂ e ↔ DefinedWithPowers I P ρ₃ e)) := by
    intro e he
    simp only [withoutFunctionsOrVariable, Bool.or_eq_true, without_variables_iff,
        List.mem_singleton] at he
    refine he.imp (fun h => ?_) fun h => ?_
    · have := fun n hn => h₁ n (h n hn)
      exact ⟨evalWithPowers_congr I P e this, definedWithPowers_congr I P e this⟩
    · have := fun n hn => h₂ n (h n hn)
      exact ⟨evalWithPowers_congr I P e this, definedWithPowers_congr I P e this⟩
  have pd : ∀ e, withoutFunctionsOrVariable us x e = true → DefinedWithPowers I P ρ₁ e → DefinedWithPowers I P ρ₂ e →
      DefinedWithPowers I P ρ₃ e :=
    fun e he a b => (pc e he).elim (fun h => h.2.1 a) fun h => h.2.1 b
  induction e with
  | var | int | const => trivial
  | app1 o a ih =>
    cases o with
    | neg | sin | cos | exp => exact ih hm d₁ d₂
    | _ => exact pd _ hm d₁ d₂
  | app2 o a b iha ihb =>
    cases o with
    | add | sub | mul =>
      simp only [definednessSeparates, Bool.and_eq_true] at hm
      exact ⟨iha hm.1 d₁.1 d₂.1, ihb hm.2 d₁.2 d₂.2⟩
    | div =>
      simp only [definednessSeparates, Bool.and_eq_true] at hm
      refine ⟨iha hm.1 d₁.1 d₂.1, pd b hm.2 d₁.2.1 d₂.2.1, ?_⟩
      rcases pc b hm.2 with h | h
      · exact h.1 ▸ d₁.2.2
      · exact h.1 ▸ d₂.2.2
    | root => exact pd _ hm d₁ d₂
  | _ => exact pd _ hm d₁ d₂

end Reading

section Statement

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {us : List String} {x : String}

/-- The assignment for the bound variable `v`, with the functions `us` read at `v`. -/
theorem with_function_values_at_update (hx : x ∉ us) (env : String → 𝕜) (v : 𝕜) :
    withFunctionValuesAt I us (Function.update env x v x) (Function.update env x v) =
      Function.update (withFunctionValuesAt I us v env) x v := by
  funext n
  by_cases h : n = x
  · subst h; simp [withFunctionValuesAt, hx]
  · by_cases hu : n ∈ us <;> simp [withFunctionValuesAt, hu, Function.update_of_ne h]

/-- What has to be checked to pass from constants to functions: a check on the expressions. -/
def constantsReplaceable (us : List String) (x : String) (F G : Expr)
    (ints : List (String × Expr)) : Bool :=
  !us.contains x && definednessSeparates us x F && bindersWithoutVariables us F &&
    withoutVariables us G &&
    ints.all fun i => bindersWithoutVariables us i.2 &&
      i.2.varList.all fun n => !us.contains n || F.varList.contains n

/-- The integrand with functions has a value near `t`: then so has the integrand with the constants
that the functions are at `t`. -/
theorem eventually_definedWithPowers_with_function_values_at (hx : x ∉ us) {F : Expr}
    (hm : definednessSeparates us x F = true)
    (hb : bindersWithoutVariables us F = true) {env : String → 𝕜} {t : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) (F.withFunctions us x)) :
    ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update (withFunctionValuesAt I us t env) x v) F := by
  have key : ∀ v, DefinedWithPowers I P (Function.update env x v) (F.withFunctions us x) →
      DefinedWithPowers I P (Function.update (withFunctionValuesAt I us v env) x v) F := fun v hv => by
    have := ((definedWithPowers_with_functions _ F hb).1.1 hv).1
    rwa [with_function_values_at_update hx] at this
  have ht := key t h.self_of_nhds
  refine h.mono fun v hv => definedWithPowers_of_definedness_separates (fun n hn => ?_) (fun n hn => ?_) F hm
      (key v hv) ht
  · by_cases hnx : n = x
    · subst hnx; simp
    · simp [Function.update_of_ne hnx, withFunctionValuesAt, hn]
  · simp [Function.update_of_ne hn]

/-- **From constants to functions of `x`.**  If the rule `∫ F dx = G` with the integrals `ints`
holds for constants `us`, it holds for any functions `us` of `x`.  The conditions `cs'` for the
functions must give the conditions `cs` for their values at each point near which the integrand has
a value. -/
theorem reductionHoldsForAllExponents_with_functions {cs cs' : List Condition} {F G : Expr}
    {ints : List (String × Expr)}
    (hok : constantsReplaceable us x F G ints = true)
    (hc : ∀ env : String → 𝕜, (∀ c ∈ cs', ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) (F.withFunctions us x)) →
        ∀ c ∈ cs, ConditionHoldsWithPowers I P (withFunctionValuesAt I us t env) c)
    (h : ReductionHoldsForAllExponents I P x cs F G ints) :
    ReductionHoldsForAllExponents I P x cs' (F.withFunctions us x) G
      (ints.map fun i => (i.1, i.2.withFunctions us x)) := by
  simp only [constantsReplaceable, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hx, hm⟩, hb⟩, hG⟩, hi⟩ := hok
  intro env hcs t hF
  have H := fun s
      (hs : ∀ᶠ v in 𝓝 s, DefinedWithPowers I P (Function.update env x v) (F.withFunctions us x)) =>
    h (withFunctionValuesAt I us s env) (hc env hcs s hs) s
        (eventually_definedWithPowers_with_function_values_at hx hm hb hs)
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ?_⟩
  · obtain ⟨i, hi1, rfl⟩ := List.mem_map.1 hi'
    refine hF.eventually_nhds.mono fun s hs => ?_
    refine (definedWithPowers_with_functions _ i.2 (hi i hi1).1).1.2 ⟨?_, fun n hn hu => ?_⟩
    · rw [with_function_values_at_update hx]
      exact ((H s hs).1 i hi1).self_of_nhds
    · exact ((definedWithPowers_with_functions _ F hb).1.1 hs.self_of_nhds).2 n
        (((hi i hi1).2 n hn).resolve_left (absurd hu)) hu
  · have hn : (ints.map fun i => (i.1, i.2.withFunctions us x)).map (·.1) = ints.map (·.1) := by
      simp [Function.comp_def]
    have he : ∀ v, ∀ n ∈ G.varList, assignmentWithIntegralValues env (ints.map (·.1)) Φ x v n =
        assignmentWithIntegralValues (withFunctionValuesAt I us t env) (ints.map (·.1)) Φ x v n := fun v n hn => by
      have hu := without_variables_iff.1 hG n hn
      simp [assignmentWithIntegralValues, Function.update_apply, withFunctionValuesAt, hu]
    obtain ⟨h₁, h₂⟩ := (H t hF).2 Φ fun i hi1 => by
      have := hΦ _ (List.mem_map_of_mem hi1)
      rwa [(evalWithPowers_with_functions _ i.2 (hi i hi1).1).1, with_function_values_at_update hx] at this
    rw [hn]
    refine ⟨h₁.mono fun v => (definedWithPowers_congr I P G (he v)).2, ?_⟩
    rw [(evalWithPowers_with_functions _ F hb).1, with_function_values_at_update hx]
    exact h₂.congr_of_eventuallyEq (.of_forall fun v => evalWithPowers_congr I P G (he v))

end Statement

end OSR.Toolkit
