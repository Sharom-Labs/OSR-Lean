module

public import OSR.Heads.Rewrites
public import OSR.HeadSemantics
public import OSR.Toolkit.ExcludedPoints

@[expose] public section

/-!
# Rules that write a function in the integrand differently

RUBI's `∫ u^m v^n dx = ∫ (a + b x)^m (c + d x)^n dx`, for a `u` and a `v` that are linear in `x`,
has functions `u(x)` and `v(x)` in the integrand and the conditions `osr1#rewrites[u(x), a + b x]`
and `osr1#rewrites[v(x), c + d x]`.  Such a rule holds for every integrand, over ℝ and over ℂ.

A form such as `a + b x^n` with a symbolic `n` has no value at `x = 0`, and `u(x)` may well have
one. Such a rule leaves out the point `x = 0` (`CalculusRule.excluded`), and its condition is
`osr1#rewrites[u(x) + 0/x, a + b x^n]`: it asks nothing at `x = 0`, and the same as before at every
other point.

* `Expr.replaceFunctions σ x e`: `e` with `g` in place of `u(x)`, for each pair `(u, g)` of `σ`;
* `reductionHoldsForAllExponents_replace_functions`: `∫ F dx = ∫ F.replaceFunctions σ x dx`, away from the
  points left out;
* `zerosIsolated`: the expressions whose zeros a rule may leave out;
* `IsFunctionRewriting r`: the rule `r` has this form.  The pairs are read off its conditions;
* `holdsForAllExponentsWithHeads_real_of_function_rewriting`, `holdsForAllExponentsWithHeads_complex_of_function_rewriting`: `r` holds.
-/

namespace OSR

/-- Whether an argument list is the variable `x` alone. -/
def Expr.isVariableArgument (x : String) : Expr → Bool
  | .cons (.var y) .nil => decide (y = x)
  | _ => false

/-- `e` with `g` in place of `u(x)` for each pair `(u, g)` of `σ` (not inside binders). -/
def Expr.replaceFunctions (σ : List (String × Expr)) (x : String) : Expr → Expr
  | .var n => .var n
  | .int z => .int z
  | .const c => .const c
  | .app1 o a => .app1 o (a.replaceFunctions σ x)
  | .app2 o a b => .app2 o (a.replaceFunctions σ x) (b.replaceFunctions σ x)
  | .pow a b => .pow (a.replaceFunctions σ x) (b.replaceFunctions σ x)
  | .nil => .nil
  | .cons a r => .cons (a.replaceFunctions σ x) (r.replaceFunctions σ x)
  | .head s a => .head s (a.replaceFunctions σ x)
  | .fn f a => if a.isVariableArgument x then (σ.lookup f).getD (.fn f a)
      else .fn f (a.replaceFunctions σ x)
  | .bind s y b a => .bind s y b a

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem eq_of_is_variable_argument {x : String} {a : Expr} (h : a.isVariableArgument x = true) :
    a = .cons (.var x) .nil := by
  unfold Expr.isVariableArgument at h
  split at h
  · rw [of_decide_eq_true h]
  · exact absurd h Bool.false_ne_true

theorem mem_of_lookup_eq_some {f : String} {g : Expr} :
    ∀ {σ : List (String × Expr)}, σ.lookup f = some g → (f, g) ∈ σ
  | [], h => by simp at h
  | (a, b) :: σ, h => by
    by_cases hf : f = a
    · subst hf
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hf' : (f == a) = false := by simpa using hf
      simp only [List.lookup, hf'] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem closed_replace_functions {σ : List (String × Expr)} {x : String} {e : Expr}
    (h : e.closed = true) : (e.replaceFunctions σ x).closed = true := by
  induction e with
  | var | nil | cons | head | fn | bind => simp [Expr.closed] at h
  | int | const => rfl
  | app1 o a ih => exact ih h
  | app2 o a b iha ihb =>
    simp only [Expr.closed, Bool.and_eq_true] at h
    simp only [Expr.replaceFunctions, Expr.closed, iha h.1, ihb h.2, Bool.and_self]
  | pow a b iha ihb =>
    simp only [Expr.closed, Bool.and_eq_true] at h
    simp only [Expr.replaceFunctions, Expr.closed, iha h.1, ihb h.2, Bool.and_self]

section Statement

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {σ : List (String × Expr)} {x : String}

/-- If each `u(x)` can be written as `g` near `t`, for the pairs `(u, g)` of `σ`, then an expression
that is defined near `t` stays defined there with `g` in place of `u(x)`, and keeps its value. -/
theorem eventually_replace_functions {env : String → 𝕜} {t : 𝕜}
    (hσ : ∀ p ∈ σ, (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v)
        (.fn p.1 (.cons (.var x) .nil))) →
      ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) p.2 ∧
        evalWithPowers I P (Function.update env x v) (.fn p.1 (.cons (.var x) .nil)) =
          evalWithPowers I P (Function.update env x v) p.2) (e : Expr) :
    ((∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) e) →
      ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) (e.replaceFunctions σ x) ∧
        evalWithPowers I P (Function.update env x v) (e.replaceFunctions σ x) =
          evalWithPowers I P (Function.update env x v) e) ∧
    ((∀ᶠ v in 𝓝 t, DefinedArgumentsWithPowers I P (Function.update env x v) e) →
      ∀ᶠ v in 𝓝 t, DefinedArgumentsWithPowers I P (Function.update env x v) (e.replaceFunctions σ x) ∧
        evalArgumentsWithPowers I P (Function.update env x v) (e.replaceFunctions σ x) =
          evalArgumentsWithPowers I P (Function.update env x v) e) := by
  induction e with
  | var | int | const | nil | bind =>
    exact ⟨fun h => h.mono fun _ hv => ⟨hv, rfl⟩, fun h => h.mono fun _ hv => ⟨hv, rfl⟩⟩
  | app1 o a ih =>
    refine ⟨fun h => ?_, fun h => h.mono fun _ hv => False.elim hv⟩
    have ha := h.mono fun v (hv : DefinedWithPowers I P (Function.update env x v) (.app1 o a)) =>
      show DefinedWithPowers I P (Function.update env x v) a by
        cases o with
        | neg | sin | cos | exp => exact hv
        | _ => exact hv.1
    filter_upwards [h, ih.1 ha] with v hv hr
    obtain ⟨h₁, h₂⟩ := hr
    refine ⟨?_, by cases o <;> simp only [Expr.replaceFunctions, evalWithPowers, h₂]⟩
    cases o with
    | neg | sin | cos | exp => exact h₁
    | _ => simp only [Expr.replaceFunctions, DefinedWithPowers, h₂]; exact ⟨h₁, hv.2⟩
  | app2 o a b iha ihb =>
    refine ⟨fun h => ?_, fun h => h.mono fun _ hv => False.elim hv⟩
    have ha := h.mono fun v (hv : DefinedWithPowers I P (Function.update env x v) (.app2 o a b)) =>
      show DefinedWithPowers I P (Function.update env x v) a by cases o <;> exact hv.1
    have hb := h.mono fun v (hv : DefinedWithPowers I P (Function.update env x v) (.app2 o a b)) =>
      show DefinedWithPowers I P (Function.update env x v) b by
        cases o with
        | add | sub | mul => exact hv.2
        | div | root => exact hv.2.1
    filter_upwards [h, iha.1 ha, ihb.1 hb] with v hv hr hs
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨h₃, h₄⟩ := hs
    refine ⟨?_, by cases o <;> simp only [Expr.replaceFunctions, evalWithPowers, h₂, h₄]⟩
    cases o with
    | add | sub | mul => exact ⟨h₁, h₃⟩
    | div | root =>
      simp only [Expr.replaceFunctions, DefinedWithPowers, h₂, h₄]
      exact ⟨h₁, h₃, hv.2.2⟩
  | pow a b iha ihb =>
    refine ⟨fun h => ?_, fun h => h.mono fun _ hv => False.elim hv⟩
    filter_upwards [h, iha.1 (h.mono fun _ hv => hv.1), ihb.1 (h.mono fun _ hv => hv.2.1)]
      with v hv hr hs
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨h₃, h₄⟩ := hs
    refine ⟨?_, by simp only [Expr.replaceFunctions, evalWithPowers, h₂, h₄]⟩
    simp only [Expr.replaceFunctions, DefinedWithPowers, h₂, h₄]
    exact ⟨h₁, h₃, hv.2.2.imp_left fun hc => ⟨closed_replace_functions hc.1, hc.2⟩⟩
  | cons a b iha ihb =>
    refine ⟨fun h => h.mono fun _ hv => False.elim hv, fun h => ?_⟩
    filter_upwards [iha.1 (h.mono fun _ hv => hv.1), ihb.2 (h.mono fun _ hv => hv.2)] with v hr hs
    exact ⟨⟨hr.1, hs.1⟩, by simp only [Expr.replaceFunctions, evalArgumentsWithPowers, hr.2, hs.2]⟩
  | head s a ih =>
    refine ⟨fun h => ?_, fun h => h.mono fun _ hv => False.elim hv⟩
    filter_upwards [h, ih.2 (h.mono fun _ hv => hv.1)] with v hv hr
    refine ⟨?_, by simp only [Expr.replaceFunctions, evalWithPowers, hr.2]⟩
    simp only [Expr.replaceFunctions, DefinedWithPowers, hr.2]
    exact ⟨hr.1, hv.2⟩
  | fn f a ih =>
    refine ⟨fun h => ?_, fun h => h.mono fun _ hv => False.elim hv⟩
    by_cases hx : a.isVariableArgument x = true
    · obtain rfl := eq_of_is_variable_argument hx
      cases hf : σ.lookup f with
      | none =>
        have e₁ : (Expr.fn f (.cons (.var x) .nil)).replaceFunctions σ x =
            .fn f (.cons (.var x) .nil) := by
          rw [Expr.replaceFunctions, ite_eq_left hx, hf, Option.getD_none]
        rw [e₁]
        exact h.mono fun _ hv => ⟨hv, rfl⟩
      | some g =>
        have e₁ : (Expr.fn f (.cons (.var x) .nil)).replaceFunctions σ x = g := by
          rw [Expr.replaceFunctions, ite_eq_left hx, hf, Option.getD_some]
        rw [e₁]
        exact (hσ _ (mem_of_lookup_eq_some hf) h).mono fun _ hv => ⟨hv.1, hv.2.symm⟩
    · have e₁ : (Expr.fn f a).replaceFunctions σ x = .fn f (a.replaceFunctions σ x) := by
        rw [Expr.replaceFunctions, ite_eq_right hx]
      rw [e₁]
      filter_upwards [h, ih.2 (h.mono fun _ hv => hv.1)] with v hv hr
      refine ⟨?_, by simp only [evalWithPowers, hr.2]⟩
      simp only [DefinedWithPowers, hr.2]
      exact ⟨hr.1, hv.2⟩

/-- `I` reads `osr1#rewrites[f, g]`: near every point near which `f` is defined, `g` is defined and
has the same value. -/
def ReadsRewrites (I : FieldInterpretation 𝕜) : Prop :=
  ∀ f g, I.ext.pred Heads.rewritesSymbol [f, g] [] →
    ∀ t, (∀ᶠ v in 𝓝 t, f.dom v) → ∀ᶠ v in 𝓝 t, g.dom v ∧ f.val v = g.val v

theorem reads_rewrites_real {E : HeadInterpretation ℝ} {l : List HeadSemantics} (hl : Heads.rewrites ∈ l)
    (hE : E.Admits HeadSemantics.real l) : ReadsRewrites (FieldInterpretation.real.withHeadInterpretation E) :=
  fun f g => (hE _ hl _ rfl [f, g] []).1

theorem reads_rewrites_complex {E : HeadInterpretation ℂ} {l : List HeadSemantics} (hl : Heads.rewrites ∈ l)
    (hE : E.Admits HeadSemantics.complex l) : ReadsRewrites (FieldInterpretation.complex.withHeadInterpretation E) :=
  fun f g => (hE _ hl _ rfl [f, g] []).1

/-- `u(x)` can be written as `g` away from the zeros of `es`, for each pair `(u, g)` of `σ`. -/
def rewriteConditions (σ : List (String × Expr)) (x : String) (es : List Expr) : List Condition :=
  σ.map fun p => .pred Heads.rewritesSymbol x (.cons (undefinedAtZerosOf (.fn p.1 (.cons (.var x) .nil)) es)
    (.cons p.2 .nil)) .nil

/-- **`∫ F dx = ∫ H dx`, where `H` is `F` with `g` in place of `u(x)`** for each pair `(u, g)` of
`σ`, if each `u(x)` can be written as `g`.  All of it is away from the zeros of `es`. -/
theorem reductionHoldsForAllExponents_replace_functions (hR : ReadsRewrites I) {n : String} (hn : n ≠ x)
    {cs : List Condition} {es : List Expr} (hcs : ∀ c ∈ rewriteConditions σ x es, c ∈ cs) (F : Expr) :
    ReductionHoldsForAllExponents I P x cs (undefinedAtZerosOf F es) (.var n) [(n, F.replaceFunctions σ x)] := by
  intro env hc t hF
  have hF' : ExcludedExpressionsNonzeroNear I P env x t F es := hF.mono fun _ hv => (definedWithPowers_excludedExpressionsNonzero I P _ F es).1 hv
  have key := (eventually_replace_functions (I := I) (P := P) (σ := σ) (x := x) (env := env)
    (t := t) (fun p hp hu => by
      have h : ConditionHoldsWithPowers I P env (.pred Heads.rewritesSymbol x
          (.cons (undefinedAtZerosOf (.fn p.1 (.cons (.var x) .nil)) es) (.cons p.2 .nil)) .nil) :=
        hc _ (hcs _ (List.mem_map.2 ⟨p, hp, rfl⟩))
      have h₁ := hR _ _ h.2.2 t ((hu.and hF').mono fun _ hv =>
        (definedWithPowers_excludedExpressionsNonzero I P _ _ es).2 ⟨hv.1, hv.2.2⟩)
      exact h₁.mono fun _ hv => ⟨hv.1, (evalWithPowers_excludedExpressionsNonzero I P _ _ es).symm.trans hv.2⟩) F).1
    (hF'.mono fun _ hv => hv.1)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact key.mono fun _ hv => hv.1
  · have h₁ := hΦ _ List.mem_cons_self
    rw [evalWithPowers_excludedExpressionsNonzero, ← key.self_of_nhds.2]
    refine h₁.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp [evalWithPowers, assignmentWithIntegralValues, Function.update_of_ne hn]

/-! ### The points left out -/

/-- `a + b x` has no zero near `t`, except possibly `t`, if `a` and `b` are not both 0. -/
theorem eventually_ne_zero_linear_of_or {a b : 𝕜} (h : a ≠ 0 ∨ b ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, a + b * v ≠ 0 := by
  by_cases hb : b = 0
  · exact .of_forall fun v => by simpa [hb] using h
  · exact eventually_ne_zero_linear a hb t

/-- `a + b x^2` has no zero near `t`, except possibly `t`, if `a` and `b` are not both 0. -/
theorem eventually_ne_zero_square_of_or {a b : 𝕜} (h : a ≠ 0 ∨ b ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, a + b * v ^ 2 ≠ 0 := by
  by_cases hb : b = 0
  · exact .of_forall fun v => by simpa [hb] using h
  by_cases h₀ : a + b * t ^ 2 = 0
  · filter_upwards [self_mem_nhdsWithin, eventually_ne_zero_linear t (one_ne_zero (α := 𝕜)) t]
      with v hv hw
    have e : a + b * v ^ 2 = b * (v - t) * (t + 1 * v) := by linear_combination h₀
    rw [e]
    exact mul_ne_zero (mul_ne_zero hb (sub_ne_zero.2 hv)) hw
  · have hc : ContinuousAt (fun v : 𝕜 => a + b * v ^ 2) t :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousAt
    exact (hc.eventually_ne h₀).filter_mono nhdsWithin_le_nhds

/-- The condition `a ≠ 0 ∨ b ≠ 0`. -/
def notBothZero (a b : String) : Condition := .or (.ne (.var a) (.int 0)) (.ne (.var b) (.int 0))

/-- Whether a rule with the conditions `cs` may leave out the zeros of an expression: it is `x`, or
`a + b x` or `a + b x^2` with the condition that `a` and `b` are not both 0. -/
def zerosIsolated (cs : List Condition) (x : String) : Expr → Bool
  | .var y => decide (y = x)
  | .app2 .add (.var a) (.app2 .mul (.var b) (.var y)) =>
    decide (y = x ∧ a ≠ x ∧ b ≠ x) && cs.any fun c => decide (c = notBothZero a b)
  | .app2 .add (.var a) (.app2 .mul (.var b) (.pow (.var y) (.int 2))) =>
    decide (y = x ∧ a ≠ x ∧ b ≠ x) && cs.any fun c => decide (c = notBothZero a b)
  | _ => false

theorem ne_zero_or_of_any {cs : List Condition} {env : String → 𝕜} {a b : String}
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) (h : (cs.any fun c => decide (c = notBothZero a b)) = true) :
    env a ≠ 0 ∨ env b ≠ 0 := by
  obtain ⟨c, hm, hd⟩ := List.any_eq_true.1 h
  have h₁ := hc c hm
  rw [of_decide_eq_true hd] at h₁
  simpa [notBothZero, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h₁

theorem eventually_ne_zero_of_zeros_isolated (hP : ∀ (u : 𝕜) (k : ℤ), P.pow u k = u ^ k)
    {cs : List Condition} {env : String → 𝕜} (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) {e : Expr}
    (he : zerosIsolated cs x e = true) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, DefinedWithPowers I P (Function.update env x v) e ∧
      evalWithPowers I P (Function.update env x v) e ≠ 0 := by
  unfold zerosIsolated at he
  split at he
  · rw [of_decide_eq_true he]
    refine (eventually_ne_zero_linear 0 (one_ne_zero (α := 𝕜)) t).mono fun v hv => ⟨trivial, ?_⟩
    simpa [evalWithPowers] using hv
  · rw [Bool.and_eq_true] at he
    obtain ⟨hy, ha, hb⟩ := of_decide_eq_true he.1
    rw [hy]
    refine (eventually_ne_zero_linear_of_or (ne_zero_or_of_any hc he.2) t).mono fun v hv =>
      ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    simpa only [evalWithPowers, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
      using hv
  · rw [Bool.and_eq_true] at he
    obtain ⟨hy, ha, hb⟩ := of_decide_eq_true he.1
    rw [hy]
    refine (eventually_ne_zero_square_of_or (ne_zero_or_of_any hc he.2) t).mono fun v hv =>
      ⟨⟨trivial, trivial, trivial, trivial, .inl ⟨rfl, 2, I.toInt?_cast 2, fun h =>
        absurd h (by decide)⟩⟩, ?_⟩
    simpa only [evalWithPowers, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb,
      hP, zpow_ofNat] using hv
  · exact absurd he Bool.false_ne_true

end Statement

section Rules

variable {r : CalculusRule}

/-- The function `u` of `u(x)`, or of `u(x) + 0/e₁ + …` (`undefinedAtZerosOf`). -/
def functionName : Expr → Option String
  | .fn u _ => some u
  | .app2 .add f _ => functionName f
  | _ => none

/-- The pairs `(u, g)` of the conditions `osr1#rewrites[u(x), g]`. -/
def rewrittenFunctions : List Condition → List (String × Expr)
  | .pred _ _ (.cons f (.cons g .nil)) _ :: cs =>
    match functionName f with
    | some u => (u, g) :: rewrittenFunctions cs
    | none => rewrittenFunctions cs
  | _ :: cs => rewrittenFunctions cs
  | [] => []

/-- The conditions that are not predicates of functions. -/
def otherConditions : List Condition → List Condition
  | .pred _ _ _ _ :: cs => otherConditions cs
  | c :: cs => c :: otherConditions cs
  | [] => []

/-- The rule `r` is `∫ F dx = ∫ H dx`, where `H` is `F` with the functions rewritten as the
conditions say, away from the points that it leaves out.  Any further conditions come last. -/
structure IsFunctionRewriting (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals =
    [("I1", r.body.replaceFunctions (rewrittenFunctions r.conditions) r.x)] := by rfl
  conditions : r.conditions = rewriteConditions (rewrittenFunctions r.conditions) r.x r.excluded ++
    otherConditions r.conditions := by rfl
  excluded : r.excluded.all (zerosIsolated r.conditions r.x) = true := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_function_rewriting {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (hP : ∀ (u : 𝕜) (k : ℤ), P.pow u k = u ^ k) (hR : ReadsRewrites I)
    (hr : IsFunctionRewriting r) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h := reductionHoldsForAllExponents_replace_functions (P := P) (σ := rewrittenFunctions r.conditions)
    (x := r.x) hR (n := "I1") (by rw [hr.x]; decide) (cs := r.conditions) (es := r.excluded)
    (fun c hc => by rw [hr.conditions]; exact List.mem_append_left _ hc) r.body
  rw [← hr.integrals, ← hr.result] at h
  have h' : ExcludedPointsAreIsolatedForAllExponents I P r.x r.conditions r.body r.excluded := fun env hc t _ e he =>
    eventually_ne_zero_of_zeros_isolated hP hc (List.all_eq_true.1 hr.excluded e he) t
  rcases hx : r.excluded with _ | ⟨e, es⟩
  · rw [hx] at h
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hx, CalculusRule.HoldsForIntegrandWithPowers, hr.shape]
    exact h
  · rw [hx] at h h'
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hx, CalculusRule.HoldsForIntegrandWithPowers, hr.shape]
    exact ⟨h', h⟩

/-- **A rule that only writes functions differently holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_function_rewriting (hr : IsFunctionRewriting r) :
    r.HoldsForAllExponentsWithHeads [Heads.rewrites] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_function_rewriting (fun u k => Real.rpow_intCast u k)
    (reads_rewrites_real List.mem_cons_self hE) hr

/-- **A rule that only writes functions differently holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_function_rewriting (hr : IsFunctionRewriting r) :
    r.HoldsForAllExponentsWithHeads [Heads.rewrites] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_function_rewriting (fun u k => Complex.cpow_intCast u k)
    (reads_rewrites_complex List.mem_cons_self hE) hr

end Rules

end OSR.Toolkit
