module

public import OSR.FractionalPower.PrincipalValues
import Mathlib.Data.String.Basic
import OSR.Rewrite

@[expose] public section

/-!
# Rules with roots of constants: other parameters, or a new parameter for the root

`PrincipalValues` derives the statement with principal values from the older one only for rules without roots of
constants.  A rule with such a root, `√(b² - 4 a c)`, needs one of two arguments, and neither touches the toolkits:

* `holdsWithPrincipalValuesWithHeads_of_constant_as_parameter`: write `s` for the root.  The rule with the
  parameter `s` and the condition `s² = b² - 4 a c` has no root of a constant, so the older statement of it is enough.
* `holdsWithPrincipalValuesWithHeads_of_other_parameters`: for each choice of the parameters give another one, with
  the same integrand and result, for which the older statement speaks.  For a base `F` that is a negative real,
  `F ^ (g u) = (√F) ^ (2 g u)` and `√F` is off the cut.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule with `f` applied to each of its expressions, and with the conditions `cs`. -/
def _root_.OSR.Calculus.CalculusRule.mapExpressions (r : CalculusRule) (f : Expr → Expr) (cs : List Condition) : CalculusRule :=
  { r with
    body := f r.body
    result := f r.result
    conditions := cs
    integrals := r.integrals.map fun i => (i.1, f i.2)
    substs := r.substs.map fun i => (i.1, f i.2)
    excluded := r.excluded.map f
    offCutReal := r.offCutReal.map f
    offCutComplex := r.offCutComplex.map f }

/-- `σ` is `env`, with other values for the variables that vary. -/
def AgreesOffVarying (varying : List String) (env σ : String → 𝕜) : Prop := ∀ n, n ∉ varying → σ n = env n

/-- **Other parameters.**  For each assignment `env` that satisfies the conditions, let `env'` satisfy the conditions
of the rule `r.mapExpressions f cs`, such that the integrand, the result, and the residual integrals have the same
values.  Then the statement for that rule gives the statement for `r`. -/
theorem holdsOnDomain_of_other_parameters {r : CalculusRule} {f : Expr → Expr} {cs : List Condition}
    {D D' : (String → 𝕜) → Expr → Prop} {C C' : (String → 𝕜) → Condition → Prop} (hlimit : r.shape ≠ .limit)
    (hderiv : r.shape ≠ .deriv) (hsubst : r.shape ≠ .antiderivSubst)
    (h : ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C' env c) → ∃ env' : String → 𝕜, (∀ c ∈ cs, C env' c) ∧
      (∀ n ∈ r.varyingVariables, env' n = env n) ∧
      ∀ σ σ' : String → 𝕜, AgreesOffVarying r.varyingVariables env σ → AgreesOffVarying r.varyingVariables env' σ' →
        (∀ n ∈ r.varyingVariables, σ' n = σ n) →
        (D' σ r.body → D σ' (f r.body)) ∧ evalWithPowers I P σ' (f r.body) = evalWithPowers I P σ r.body ∧
        ∀ e ∈ r.claimedExpressions, (D σ' (f e) → D' σ e) ∧ evalWithPowers I P σ' (f e) = evalWithPowers I P σ e)
    (hr : (r.mapExpressions f cs).HoldsOnDomain I P D C (f r.body)) : r.HoldsOnDomain I P D' C' r.body := by
  have hx : r.x ∈ r.varyingVariables := List.mem_cons_self
  have hholes : ∀ n ∈ r.integrals.map (·.1), n ∈ r.varyingVariables := fun n hn => List.mem_cons_of_mem _ hn
  have up : ∀ (env : String → 𝕜) (v : 𝕜), AgreesOffVarying r.varyingVariables env (Function.update env r.x v) :=
    fun env v n hn => Function.update_of_ne (fun e => hn (by rw [e]; exact hx)) _ _
  have upΦ : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜), AgreesOffVarying r.varyingVariables env
      (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) := fun env Φ v n hn => by
    have e : n ≠ r.x := fun e => hn (by rw [e]; exact hx)
    rw [assignmentWithIntegralValues, Function.update_of_ne e, ite_eq_right fun h => hn (hholes n h)]
  have hG : r.result ∈ r.claimedExpressions := List.mem_cons_self
  have hI : ∀ i ∈ r.integrals, i.2 ∈ r.claimedExpressions := fun i hi =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  have hn : (r.integrals.map fun i => (i.1, f i.2)).map (·.1) = r.integrals.map (·.1) := by simp
  unfold CalculusRule.HoldsOnDomain at hr ⊢
  simp only [CalculusRule.mapExpressions, hn, List.forall_mem_map] at hr
  cases hs : r.shape <;> simp only [hs] at hr ⊢ <;>
    try first | exact absurd hs hlimit | exact absurd hs hderiv | exact absurd hs hsubst
  all_goals
    intro env hc t ht
    obtain ⟨env', hc', henv, hv⟩ := h env hc
    have hu : ∀ v, _ := fun v => hv _ _ (up env v) (up env' v) fun n hn => by
      by_cases e : n = r.x
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e, henv n hn]
    have huΦ : ∀ (Φ : String → 𝕜 → 𝕜) (v), _ := fun Φ v => hv _ _ (upΦ env Φ v) (upΦ env' Φ v) fun n hn => by
      unfold assignmentWithIntegralValues
      by_cases e : n = r.x
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e, henv n hn]
    have hr := hr env' hc' t (ht.mono fun v => (hu v).1)
  · rw [(hu t).2.1] at hr
    simp only [((hu _).2.2 _ hG).2] at hr
    exact ⟨hr.1.mono fun v => ((hu v).2.2 _ hG).1, hr.2⟩
  · refine ⟨fun i hi => (hr.1 i hi).mono fun v => ((hu v).2.2 _ (hI i hi)).1, fun Φ hΦ => ?_⟩
    have h2 := hr.2 Φ fun i hi => by rw [((hu t).2.2 _ (hI i hi)).2]; exact hΦ i hi
    rw [(hu t).2.1] at h2
    simp only [((huΦ Φ _).2.2 _ hG).2] at h2
    exact ⟨h2.1.mono fun v => ((huΦ Φ v).2.2 _ hG).1, h2.2⟩
  · intro Φ hΦ
    have h2 := hr Φ fun i hi => by rw [((huΦ Φ t).2.2 _ (hI i hi)).2]; exact hΦ i hi
    rw [(hu t).2.1] at h2
    simp only [((huΦ Φ _).2.2 _ hG).2] at h2
    exact ⟨fun i hi => (h2.1 i hi).mono fun v => ((huΦ Φ v).2.2 _ (hI i hi)).1,
      h2.2.1.mono fun v => ((huΦ Φ v).2.2 _ hG).1, h2.2.2⟩

/-! ## A parameter for the root -/

/-- The expression with the parameter `s` for the root or power `K`.  Bodies of binder heads stay as they are. -/
def _root_.OSR.Expr.replaceConstant (e K : Expr) (s : String) : Expr :=
  match e with
  | .app1 o a => .app1 o (a.replaceConstant K s)
  | .app2 o a b => if .app2 o a b = K then .var s else .app2 o (a.replaceConstant K s) (b.replaceConstant K s)
  | .pow a e => if .pow a e = K then .var s else .pow (a.replaceConstant K s) (e.replaceConstant K s)
  | .cons a r => .cons (a.replaceConstant K s) (r.replaceConstant K s)
  | .head h a => .head h (a.replaceConstant K s)
  | .fn f a => .fn f (a.replaceConstant K s)
  | .bind h x b a => .bind h x b (a.replaceConstant K s)
  | e => e

/-- `Expr.replaceConstant` in the terms of a condition. -/
def _root_.OSR.Condition.replaceConstant (c : Condition) (K : Expr) (s : String) : Condition :=
  match c with
  | .ne a b => .ne (a.replaceConstant K s) (b.replaceConstant K s)
  | .gt a b => .gt (a.replaceConstant K s) (b.replaceConstant K s)
  | .eq a b => .eq (a.replaceConstant K s) (b.replaceConstant K s)
  | .ge a b => .ge (a.replaceConstant K s) (b.replaceConstant K s)
  | .int a => .int (a.replaceConstant K s)
  | .nint a => .nint (a.replaceConstant K s)
  | .rat a => .rat (a.replaceConstant K s)
  | .nrat a => .nrat (a.replaceConstant K s)
  | .defined a => .defined (a.replaceConstant K s)
  | .or a b => .or (a.replaceConstant K s) (b.replaceConstant K s)
  | .pred h x b a => .pred h x b a

/-- The terms of the condition do not mention `s`, and it is about no function. -/
def _root_.OSR.Condition.isTermConditionWithout (c : Condition) (s : String) : Bool :=
  match c with
  | .ne a b | .gt a b | .eq a b | .ge a b => !a.varList.contains s && !b.varList.contains s
  | .int a | .nint a | .rat a | .nrat a | .defined a => !a.varList.contains s
  | .or c d => c.isTermConditionWithout s && d.isTermConditionWithout s
  | .pred .. => false

section Replace

variable {α : Type} [Field α] {J : FieldInterpretation α} {Q : PowerExtension J} {V : PrincipalDomain α}
  {K : Expr} {s : String} {varying : List String}

theorem closed_replaceConstant (hK : K.closed = false) : ∀ e : Expr, (e.replaceConstant K s).closed = e.closed
  | .app1 o a => by simp only [Expr.replaceConstant, Expr.closed, closed_replaceConstant hK a]
  | .app2 o a b => by
    simp only [Expr.replaceConstant]
    split
    · rename_i h; rw [h, hK]; rfl
    · simp only [Expr.closed, closed_replaceConstant hK a, closed_replaceConstant hK b]
  | .pow a b => by
    simp only [Expr.replaceConstant]
    split
    · rename_i h; rw [h, hK]; rfl
    · simp only [Expr.closed, closed_replaceConstant hK a, closed_replaceConstant hK b]
  | .var _ | .int _ | .const _ | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => by
    simp only [Expr.replaceConstant, Expr.closed]

theorem variesWith_replaceConstant (hK : K.variesWith varying = false) (hs : s ∉ varying) :
    ∀ e : Expr, (e.replaceConstant K s).variesWith varying = e.variesWith varying
  | .app1 o a => variesWith_replaceConstant hK hs a
  | .app2 o a b => by
    simp only [Expr.replaceConstant]
    split
    · rename_i h; rw [h, hK]; simp [Expr.variesWith, Expr.varList, hs]
    · have h1 := variesWith_replaceConstant hK hs a
      have h2 := variesWith_replaceConstant hK hs b
      simp only [Expr.variesWith, Expr.varList, List.any_append] at h1 h2 ⊢
      rw [h1, h2]
  | .pow a b => by
    simp only [Expr.replaceConstant]
    split
    · rename_i h; rw [h, hK]; simp [Expr.variesWith, Expr.varList, hs]
    · have h1 := variesWith_replaceConstant hK hs a
      have h2 := variesWith_replaceConstant hK hs b
      simp only [Expr.variesWith, Expr.varList, List.any_append] at h1 h2 ⊢
      rw [h1, h2]
  | .cons a b => by
    have h1 := variesWith_replaceConstant hK hs a
    have h2 := variesWith_replaceConstant hK hs b
    simp only [Expr.replaceConstant, Expr.variesWith, Expr.varList, List.any_append] at h1 h2 ⊢
    rw [h1, h2]
  | .head _ a | .fn _ a => variesWith_replaceConstant hK hs a
  | .bind _ x b a => by
    have h1 := variesWith_replaceConstant hK hs a
    simp only [Expr.replaceConstant, Expr.variesWith, Expr.varList, List.any_append] at h1 ⊢
    rw [h1]
  | .var _ | .int _ | .const _ | .nil => rfl

/-- The value and the domain with a parameter for the root or power `K` of a constant. -/
theorem replaceConstant_reading (hK : K.closed = false) (hv : K.variesWith varying = false) (hs : s ∉ varying)
    {σ σ' : String → α} (hσ : ∀ n, n ≠ s → σ' n = σ n) (hσs : σ' s = evalWithPowers J Q σ K)
    (hd : HasValueOffCuts J Q V varying σ K) (e : Expr) : s ∉ e.varList →
    (evalWithPowers J Q σ' (e.replaceConstant K s) = evalWithPowers J Q σ e ∧
      evalArgumentsWithPowers J Q σ' (e.replaceConstant K s) = evalArgumentsWithPowers J Q σ e) ∧
    (HasValueOffCuts J Q V varying σ' (e.replaceConstant K s) ↔ HasValueOffCuts J Q V varying σ e) ∧
    (ArgumentsHaveValuesOffCuts J Q V varying σ' (e.replaceConstant K s) ↔ ArgumentsHaveValuesOffCuts J Q V varying σ e) := by
  induction e with
  | var n =>
    intro h
    have : n ≠ s := fun h' => h (by simp [Expr.varList, h'])
    simp [Expr.replaceConstant, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, hσ n this]
  | int n => intro _; simp [Expr.replaceConstant, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | const c => intro _; cases c; simp [Expr.replaceConstant, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | nil => intro _; simp [Expr.replaceConstant, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := ih h
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩
    · cases o <;> simp only [Expr.replaceConstant, evalWithPowers, e1]
    · cases o <;> simp only [Expr.replaceConstant, HasValueOffCuts, e1, d1]
  | app2 o a b iha ihb =>
    intro h
    simp only [Expr.varList, List.mem_append, not_or] at h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha h.1
    obtain ⟨⟨e2, -⟩, d2, -⟩ := ihb h.2
    have v1 := variesWith_replaceConstant hv hs a
    simp only [Expr.replaceConstant]
    split
    · rename_i h'
      rw [h']
      refine ⟨⟨by simp only [evalWithPowers, hσs], by rw [← h']; rfl⟩, by simp only [HasValueOffCuts, hd], by rw [← h']; exact Iff.rfl⟩
    · refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩
      · cases o <;> simp only [evalWithPowers, e1, e2]
      · cases o <;> simp only [HasValueOffCuts, e1, e2, d1, d2, v1]
  | pow a b iha ihb =>
    intro h
    simp only [Expr.varList, List.mem_append, not_or] at h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha h.1
    obtain ⟨⟨e2, -⟩, d2, -⟩ := ihb h.2
    have v1 := variesWith_replaceConstant hv hs a
    simp only [Expr.replaceConstant]
    split
    · rename_i h'
      rw [h']
      refine ⟨⟨by simp only [evalWithPowers, hσs], by rw [← h']; rfl⟩, by simp only [HasValueOffCuts, hd], by rw [← h']; exact Iff.rfl⟩
    · refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩
      · simp only [evalWithPowers, e1, e2]
      · simp only [HasValueOffCuts, e1, e2, d1, d2, v1, closed_replaceConstant hK]
  | cons a r iha ihr =>
    intro h
    simp only [Expr.varList, List.mem_append, not_or] at h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha h.1
    obtain ⟨⟨-, e2⟩, -, d2⟩ := ihr h.2
    simp only [Expr.replaceConstant, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, e1, e2, d1, d2,
      and_self]
  | head h a ih | fn h a ih =>
    intro h
    obtain ⟨⟨-, e1⟩, -, d1⟩ := ih h
    simp only [Expr.replaceConstant, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, e1, d1,
      and_self]
  | bind h x b a _ ih =>
    intro h
    have hb : ∀ n ∈ b.varList, n ≠ x → σ' n = σ n := fun n hn hx =>
      hσ n fun e => h (e ▸ mem_varList_bind.2 (Or.inl ⟨hn, hx⟩))
    obtain ⟨⟨-, e1⟩, -, d1⟩ := ih fun hn => h (mem_varList_bind.2 (Or.inr hn))
    simp only [Expr.replaceConstant, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, e1, d1,
      evalBodies_congr J x b hb, evalBodiesAsFunctions_congr J x b hb, definedSomewhere_congr J x b hb, and_self]

/-- An expression without a variable that varies: its value and its domain depend on its own variables only. -/
theorem constant_reading {σ env : String → α} (e : Expr) : (∀ n ∈ e.varList, n ∉ varying) → (∀ n ∈ e.varList, σ n = env n) →
    (evalWithPowers J Q σ e = evalWithPowers J Q env e ∧ evalArgumentsWithPowers J Q σ e = evalArgumentsWithPowers J Q env e) ∧
    (HasValueOffCuts J Q V varying σ e ↔ HasValueOffCuts J Q V [] env e) ∧
    (ArgumentsHaveValuesOffCuts J Q V varying σ e ↔ ArgumentsHaveValuesOffCuts J Q V [] env e) := by
  have nv : ∀ a : Expr, (∀ n ∈ a.varList, n ∉ varying) → a.variesWith varying = false := fun a h => by
    simpa [Expr.variesWith] using h
  have nv' : ∀ a : Expr, a.variesWith [] = false := fun a => by simp [Expr.variesWith]
  induction e with
  | var n => intro _ h; simp [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, h n (by simp [Expr.varList])]
  | int n => intros; simp [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | const c => intros; cases c; simp [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | nil => intros; simp [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro hv h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := ih hv h
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩
    · cases o <;> simp only [evalWithPowers, e1]
    · cases o <;> simp only [HasValueOffCuts, e1, d1]
  | app2 o a b iha ihb =>
    intro hv h
    simp only [Expr.varList, List.mem_append, or_imp, forall_and] at hv h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha hv.1 h.1
    obtain ⟨⟨e2, -⟩, d2, -⟩ := ihb hv.2 h.2
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩
    · cases o <;> simp only [evalWithPowers, e1, e2]
    · cases o <;> simp only [HasValueOffCuts, e1, e2, d1, d2, nv a hv.1, nv' a]
  | pow a b iha ihb =>
    intro hv h
    simp only [Expr.varList, List.mem_append, or_imp, forall_and] at hv h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha hv.1 h.1
    obtain ⟨⟨e2, -⟩, d2, -⟩ := ihb hv.2 h.2
    refine ⟨⟨?_, rfl⟩, ?_, Iff.rfl⟩
    · simp only [evalWithPowers, e1, e2]
    · simp only [HasValueOffCuts, e1, e2, d1, d2, nv a hv.1, nv' a]
  | cons a r iha ihr =>
    intro hv h
    simp only [Expr.varList, List.mem_append, or_imp, forall_and] at hv h
    obtain ⟨⟨e1, -⟩, d1, -⟩ := iha hv.1 h.1
    obtain ⟨⟨-, e2⟩, -, d2⟩ := ihr hv.2 h.2
    simp only [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, e1, e2, d1, d2, and_self]
  | head _ a ih | fn _ a ih =>
    intro hv h
    obtain ⟨⟨-, e1⟩, -, d1⟩ := ih hv h
    simp only [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, e1, d1, and_self]
  | bind _ x b a _ ih =>
    intro hv h
    have hb : ∀ n ∈ b.varList, n ≠ x → σ n = env n := fun n hn hx => h n (mem_varList_bind.2 (Or.inl ⟨hn, hx⟩))
    obtain ⟨⟨-, e1⟩, -, d1⟩ := ih (fun n hn => hv n (mem_varList_bind.2 (Or.inr hn))) fun n hn => h n (mem_varList_bind.2 (Or.inr hn))
    simp only [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, e1, d1,
      evalBodies_congr J x b hb, evalBodiesAsFunctions_congr J x b hb, definedSomewhere_congr J x b hb, and_self]

theorem conditionHoldsWithPrincipalValues_replaceConstant (hK : K.closed = false) {σ σ' : String → α}
    (hσ : ∀ n, n ≠ s → σ' n = σ n) (hσs : σ' s = evalWithPowers J Q σ K) (hd : HasValueOffCuts J Q V [] σ K) :
    ∀ c : Condition, c.isTermConditionWithout s = true → ConditionHoldsWithPrincipalValues J Q V σ c →
      ConditionHoldsWithPrincipalValues J Q V σ' (c.replaceConstant K s) := by
  have R := fun (e : Expr) (h : e.varList.contains s = false) => replaceConstant_reading (V := V) hK (by simp [Expr.variesWith]) (by simp)
    hσ hσs hd e (by simpa using h)
  exact go R
where
  go (R : ∀ e : Expr, e.varList.contains s = false →
      (evalWithPowers J Q σ' (e.replaceConstant K s) = evalWithPowers J Q σ e ∧
        evalArgumentsWithPowers J Q σ' (e.replaceConstant K s) = evalArgumentsWithPowers J Q σ e) ∧
      (HasValueOffCuts J Q V [] σ' (e.replaceConstant K s) ↔ HasValueOffCuts J Q V [] σ e) ∧
      (ArgumentsHaveValuesOffCuts J Q V [] σ' (e.replaceConstant K s) ↔ ArgumentsHaveValuesOffCuts J Q V [] σ e)) :
      ∀ c : Condition, c.isTermConditionWithout s = true → ConditionHoldsWithPrincipalValues J Q V σ c →
        ConditionHoldsWithPrincipalValues J Q V σ' (c.replaceConstant K s)
    | .or c d => fun hc h => by
      simp only [Condition.isTermConditionWithout, Bool.and_eq_true] at hc
      exact h.imp (go R c hc.1) (go R d hc.2)
    | .ne a b | .gt a b | .eq a b | .ge a b => fun hc => by
      simp only [Condition.isTermConditionWithout, Bool.and_eq_true, Bool.not_eq_true'] at hc
      simp only [Condition.replaceConstant, ConditionHoldsWithPrincipalValues, (R a hc.1).1.1, (R b hc.2).1.1, (R a hc.1).2.1, (R b hc.2).2.1]
      exact id
    | .int a | .nint a | .rat a | .nrat a | .defined a => fun hc => by
      simp only [Condition.isTermConditionWithout, Bool.not_eq_true'] at hc
      simp only [Condition.replaceConstant, ConditionHoldsWithPrincipalValues, (R a hc).1.1, (R a hc).2.1]
      exact id
    | .pred .. => fun hc => by cases hc

end Replace

/-- The rule with the parameter `s` for the square root of `d`, and with the condition `s² = d`. -/
def _root_.OSR.Calculus.CalculusRule.withRootAsParameter (r : CalculusRule) (d : Expr) (s : String) : CalculusRule :=
  r.mapExpressions (·.replaceConstant (.app2 .root d (.int 2)) s)
    (.eq (.app2 .mul (.var s) (.var s)) d :: r.conditions.map (·.replaceConstant (.app2 .root d (.int 2)) s))

/-- What `holdsWithPrincipalValuesWithHeads_of_root_as_parameter` needs of a rule; `decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.canHaveRootAsParameter (r : CalculusRule) (d : Expr) (s : String) : Bool :=
  (decide (r.shape = .antideriv) || decide (r.shape = .antiderivRec) || decide (r.shape = .antiderivShared)) &&
  r.offCutComplex.isEmpty && r.excluded.isEmpty && !d.closed && !d.variesWith r.varyingVariables &&
  !r.varyingVariables.contains s && !d.varList.contains s && !r.body.varList.contains s &&
  r.claimedExpressions.all (fun e => !e.varList.contains s) && r.conditions.all (·.isTermConditionWithout s) &&
  (r.withRootAsParameter d s).hasNoConstantBases

/-- **A parameter for a square root.**  If the older statement holds for the rule with a parameter `s`, `s² = d`,
in place of `√d`, then the rule holds with principal values: `d` may be a negative real. -/
theorem holdsWithPrincipalValuesWithHeads_of_root_as_parameter {r : CalculusRule} {hs : List HeadSemantics} (d : Expr) (s : String)
    (hb : r.canHaveRootAsParameter d s = true)
    (hd : ∀ (E : HeadInterpretation ℂ) (env : String → ℂ), (∀ c ∈ r.conditions,
      ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex env c) →
        HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex [] env d)
    (h : (r.withRootAsParameter d s).HoldsForAllExponentsWithHeads hs .complex) :
    r.HoldsWithPrincipalValuesWithHeads hs .complex := by
  simp only [CalculusRule.canHaveRootAsParameter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.not_eq_true',
    List.all_eq_true, List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hshape, hoff⟩, hex⟩, hclosed⟩, hvar⟩, hsv⟩, hsd⟩, hsF⟩, hsG⟩, hsC⟩, hno⟩ := hb
  have hno : (r.withRootAsParameter d s).hasNoConstantBases = true := hno
  have h := holdsWithPrincipalValuesWithHeads_of_holdsForAllExponentsWithHeads hno h
  refine ⟨h.1, fun E hE => ?_⟩
  obtain ⟨-, -, h3⟩ := h.2 E hE
  have hV : (r.withRootAsParameter d s).varyingVariables = r.varyingVariables := by
    simp [CalculusRule.varyingVariables, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions,
      CalculusRule.residualIntegralHoles]
  rw [hV] at h3
  refine ⟨fun hn => absurd hoff hn, fun env hc t ht e he => by simp [hex] at he, ?_⟩
  simp only [CalculusRule.withRootAsParameter, CalculusRule.mapExpressions, hoff, hex, List.map_nil, undefinedOnBranchCutsOf,
    undefinedAtZerosOf] at h3 ⊢
  set K : Expr := .app2 .root d (.int 2) with hKdef
  have hK : K.closed = false := by simp [hKdef, Expr.closed, hclosed]
  have hKv : K.variesWith r.varyingVariables = false := by
    simpa [hKdef, Expr.variesWith, Expr.varList] using hvar
  refine holdsOnDomain_of_other_parameters (f := (·.replaceConstant K s)) (by rcases hshape with (h | h) | h <;> simp [h])
    (by rcases hshape with (h | h) | h <;> simp [h]) (by rcases hshape with (h | h) | h <;> simp [h]) (fun env hc => ?_) h3
  have hdv := hd E env hc
  have hdV : ∀ n ∈ d.varList, n ∉ r.varyingVariables := by simpa [Expr.variesWith] using hvar
  set v := evalWithPowers _ (PowerExtension.complexWithHeads E) env K with hv
  have hKd : ∀ {V : List String} {σ : String → ℂ}, (∀ n ∈ d.varList, n ∉ V) → (∀ n ∈ d.varList, σ n = env n) →
      HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex V σ K ∧
        evalWithPowers _ (PowerExtension.complexWithHeads E) σ K = v := fun {V σ} hV hσ => by
    have c := constant_reading (J := FieldInterpretation.complex.withHeadInterpretation E)
      (Q := PowerExtension.complexWithHeads E) (V := .complex) d hV hσ
    have hvar : d.variesWith V = false := by simpa [Expr.variesWith] using hV
    refine ⟨?_, by simp only [hv, hKdef, evalWithPowers, c.1.1]⟩
    simp only [hKdef, HasValueOffCuts, c.2.1, hvar]
    exact ⟨hdv, trivial, (intValue?_eq_some_iff _ _).2 (by simp [evalWithPowers])⟩
  have hup : ∀ n, n ≠ s → Function.update env s v n = env n := fun n hn => Function.update_of_ne hn _ _
  have hne : ∀ n ∈ d.varList, n ≠ s := fun n hn e => hsd (e ▸ hn)
  refine ⟨Function.update env s v, ?_, fun n hn => hup n fun e => hsv (e ▸ hn), fun σ σ' hσ hσ' hσσ => ?_⟩
  · have hK0 := (hKd (V := []) (σ := env) (by simp) fun _ _ => rfl).1
    rw [List.forall_mem_cons]
    refine ⟨?_, List.forall_mem_map.2 fun c hc' => conditionHoldsWithPrincipalValues_replaceConstant hK hup
      (by rw [Function.update_self]) hK0 c (hsC c hc') (hc c hc')⟩
    have c := constant_reading (J := FieldInterpretation.complex.withHeadInterpretation E) (varying := [])
      (Q := PowerExtension.complexWithHeads E) (V := .complex) (σ := Function.update env s v) (env := env) d (by simp)
      fun n hn => hup n (hne n hn)
    simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, c.1.1, c.2.1, evalWithPowers, Function.update_self]
    refine ⟨⟨trivial, trivial⟩, hdv, ?_⟩
    rw [hv, hKdef, ← sq]
    exact Complex.cpow_ofNat_inv_pow _ 2
  · have hσs : ∀ n, n ≠ s → σ' n = σ n := fun n hn => by
      by_cases h : n ∈ r.varyingVariables
      · exact hσσ n h
      · rw [hσ' n h, hup n hn, hσ n h]
    have k := hKd hdV fun n hn => hσ n (hdV n hn)
    have R := replaceConstant_reading (J := FieldInterpretation.complex.withHeadInterpretation E)
      (Q := PowerExtension.complexWithHeads E) (V := .complex) hK hKv hsv hσs
      (by rw [hσ' s hsv, Function.update_self, k.2]) k.1
    exact ⟨(R _ hsF).2.1.2, (R _ hsF).1.1, fun e he => ⟨(R e (hsG e he)).2.1.1, (R e (hsG e he)).1.1⟩⟩

end OSR.FractionalPower
