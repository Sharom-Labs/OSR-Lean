module

public import OSR.Calculus
public import OSR.Core.CalculusRewrite
public import OSR.Rewrite
import all OSR.Core.CalculusRewrite
import OSR.Decide

@[expose] public section

/-!
# Soundness of the reference rewriter for calculus rules

No rule's proof depends on this module.
-/

namespace OSR.Calculus

open OSR Filter Topology

/-- A rule's result is a lambda or a value, to which no rule applies. -/
theorem apply?_eq_none_of_apply?_eq_some {r : CalculusRule} {t t' : CalculusTerm} (h : r.apply? t = some t') (q : CalculusRule) :
    q.apply? t' = none := by
  cases t with
  | diff y e =>
    simp only [CalculusRule.apply?] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
      · cases h
    · cases h
  | limit a y e =>
    simp only [CalculusRule.apply?] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  | integral y e =>
    simp only [CalculusRule.apply?] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
      · cases h
    · cases h
  | lam _ _ => simp [CalculusRule.apply?] at h
  | val _ => simp [CalculusRule.apply?] at h

theorem rewriteWithFirstMatchingRule_eq_none {t : CalculusTerm} (hn : ∀ q : CalculusRule, q.apply? t = none) :
    ∀ rules, rewriteWithFirstMatchingRule rules t = none
  | [] => rfl
  | q :: qs => by simp [rewriteWithFirstMatchingRule, hn q, rewriteWithFirstMatchingRule_eq_none hn qs]

theorem exists_apply?_of_rewriteWithFirstMatchingRule_eq_some : ∀ (rules : List CalculusRule) (t : CalculusTerm) (s : String × CalculusTerm),
    rewriteWithFirstMatchingRule rules t = some s → ∃ q : CalculusRule, q.apply? t = some s.2
  | [], _, _, h => by simp [rewriteWithFirstMatchingRule] at h
  | r :: rs, t, s, h => by
    simp only [rewriteWithFirstMatchingRule] at h
    split at h
    · rename_i t' ht
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨r, ht⟩
    · exact exists_apply?_of_rewriteWithFirstMatchingRule_eq_some rs t s h

/-- **Termination.**  Normalization takes at most one step: no rule applies
to the result of a rule. -/
theorem rewriteWithFirstMatchingRule_eq_none_of_eq_some (rules : List CalculusRule) (t : CalculusTerm) (s : String × CalculusTerm)
    (h : rewriteWithFirstMatchingRule rules t = some s) : rewriteWithFirstMatchingRule rules s.2 = none := by
  obtain ⟨q, hq⟩ := exists_apply?_of_rewriteWithFirstMatchingRule_eq_some rules t s h
  exact rewriteWithFirstMatchingRule_eq_none (apply?_eq_none_of_apply?_eq_some hq) _

section Instance

variable {α : Type} [Field α]

/-- Under a substitution that renames `x` to `y`, an expression whose other
variables are matched by terms not mentioning `y` evaluates as the original,
with `x` given the value `v` and the other variables their images. -/
theorem eval_and_defined_subst_of_rename_bound_variable (I : FieldInterpretation α) {x y : String} {σ : Substitution}
    (hσ : σ.find? x = some (.var y)) {e : Expr}
    (he : ∀ n ∈ e.varList, n = x ∨ y ∉ (σ.apply n).varList) (ρ : String → α) (v : α) :
    eval I (Function.update ρ y v) (e.subst σ) = eval I (Function.update (σ.inducedAssignment I ρ) x v) e ∧
      (Defined I (Function.update ρ y v) (e.subst σ) ↔
        Defined I (Function.update (σ.inducedAssignment I ρ) x v) e ∧
          ∀ n ∈ e.varList, n ≠ x → Defined I ρ (σ.apply n)) := by
  have hx : σ.apply x = .var y := by simp [Substitution.apply, hσ]
  have himg : ∀ n ∈ e.varList, n ≠ x →
      (∀ m ∈ (σ.apply n).varList, Function.update ρ y v m = ρ m) := by
    intro n hn hnx m hm
    have hy : y ∉ (σ.apply n).varList := (he n hn).resolve_left hnx
    have : m ≠ y := fun h => hy (h ▸ hm)
    simp [Function.update_of_ne this]
  have henv : ∀ n ∈ e.varList,
      σ.inducedAssignment I (Function.update ρ y v) n = Function.update (σ.inducedAssignment I ρ) x v n := by
    intro n hn
    by_cases hnx : n = x
    · subst hnx; simp [Substitution.inducedAssignment, hx, eval]
    · rw [Function.update_of_ne hnx]
      exact eval_congr I _ (himg n hn hnx)
  refine ⟨by rw [eval_substitution]; exact eval_congr I e henv, ?_⟩
  rw [defined_substitution, defined_congr I e henv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun n hn hnx => (defined_congr I _ (himg n hn hnx)).1 (h2 n hn)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun n hn => ?_⟩
    by_cases hnx : n = x
    · subst hnx; rw [hx]; trivial
    · exact (defined_congr I _ (himg n hn hnx)).2 (h2 n hn hnx)

end Instance

theorem find?_eq_var_of_matchAux {x y : String} {p e : Expr} {σ : Substitution}
    (h : matchExprExtending p e [(x, .var y)] = some σ) : σ.find? x = some (.var y) :=
  (matchExprExtending_extends_and_subst_eq p e _ σ h).1 x _ (by simp [Substitution.find?])

theorem bound_variable_notMem_varList_of_matchRespectsIndependence {r : CalculusRule} (hw : r.wellFormed = true) {σ : Substitution} {y : String}
    (hi : r.matchRespectsIndependence σ y = true) :
    (∀ n ∈ r.body.varList, n = r.x ∨ y ∉ (σ.apply n).varList) ∧
      (∀ n ∈ r.result.varList, n = r.x ∨ y ∉ (σ.apply n).varList) := by
  simp only [CalculusRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  simp only [CalculusRule.matchRespectsIndependence, List.all_eq_true, decide_eq_true_eq] at hi
  have hb : ∀ n ∈ r.body.varList, n = r.x ∨ y ∉ (σ.apply n).varList := by
    intro n hn
    rcases hw.1.1.1 n hn with h | h
    · exact Or.inl h
    · exact Or.inr (hi n h)
  refine ⟨hb, fun n hn => ?_⟩
  rcases hw.1.1.2 n hn with h | h
  · exact Or.inl h
  · exact hb n h

/-- **Instantiation soundness for derivatives.**  If a derivative rule holds,
its instance on `diff(λy. e)` holds with the input's bound variable. -/
theorem derivativeHolds_of_match {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (r : CalculusRule)
    (hw : r.wellFormed = true) (hr : DerivativeHolds I r.x r.body r.result) {y : String} {e : Expr}
    {σ : Substitution} (hm : matchExprExtending r.body e [(r.x, .var y)] = some σ)
    (hi : r.matchRespectsIndependence σ y = true) :
    DerivativeHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := bound_variable_notMem_varList_of_matchRespectsIndependence hw hi
  have hσ := find?_eq_var_of_matchAux hm
  have he : r.body.subst σ = e := (matchExprExtending_extends_and_subst_eq r.body e _ σ hm).2 σ (Substitution.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CalculusRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.inducedAssignment I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.inducedAssignment I env) t hF'
  refine ⟨(eval_and_defined_subst_of_rename_bound_variable I hσ hres env t).2.2 ⟨hG, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩, ?_⟩
  rw [(eval_and_defined_subst_of_rename_bound_variable I hσ hres env t).1]
  have hfun : (fun v => eval I (Function.update env y v) e) =
      fun v => eval I (Function.update (σ.inducedAssignment I env) r.x v) r.body := by
    funext v
    rw [← he]
    exact (eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).1
  rw [hfun]
  exact hD

/-- `derivativeHolds_of_match` for a rule with conditions, given that they hold for
every assignment of the instance. -/
theorem derivativeHolds_of_match_of_conditions {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (r : CalculusRule)
    (hw : r.wellFormed = true) (hr : DerivativeHoldsUnderConditions I r.x r.conditions r.body r.result) {y : String} {e : Expr}
    {σ : Substitution} (hm : matchExprExtending r.body e [(r.x, .var y)] = some σ)
    (hi : r.matchRespectsIndependence σ y = true)
    (hdec : ∀ env : String → 𝕜, ∀ c ∈ r.conditions, c.Holds I (σ.inducedAssignment I env)) :
    DerivativeHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := bound_variable_notMem_varList_of_matchRespectsIndependence hw hi
  have hσ := find?_eq_var_of_matchAux hm
  have he : r.body.subst σ = e := (matchExprExtending_extends_and_subst_eq r.body e _ σ hm).2 σ (Substitution.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CalculusRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.inducedAssignment I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.inducedAssignment I env) (hdec env) t hF'
  refine ⟨(eval_and_defined_subst_of_rename_bound_variable I hσ hres env t).2.2 ⟨hG, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩, ?_⟩
  rw [(eval_and_defined_subst_of_rename_bound_variable I hσ hres env t).1]
  have hfun : (fun v => eval I (Function.update env y v) e) =
      fun v => eval I (Function.update (σ.inducedAssignment I env) r.x v) r.body := by
    funext v
    rw [← he]
    exact (eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).1
  rw [hfun]
  exact hD

/-- **Instantiation soundness for limits.** -/
theorem limitHolds_of_match {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (r : CalculusRule)
    (hw : r.wellFormed = true) (hr : LimitHolds I r.x r.point r.body r.result) {y : String}
    {a e : Expr} {σ σ' : Substitution} (hm : matchExprExtending r.body e [(r.x, .var y)] = some σ)
    (hp : matchExprExtending r.point a σ = some σ') (hi : r.matchRespectsIndependence σ' y = true) :
    LimitHolds I y a e (r.result.subst σ') := by
  obtain ⟨hb, hres⟩ := bound_variable_notMem_varList_of_matchRespectsIndependence hw hi
  have hext := (matchExprExtending_extends_and_subst_eq r.point a σ σ' hp)
  have hσ : σ'.find? r.x = some (.var y) := hext.1 _ _ (find?_eq_var_of_matchAux hm)
  have he : r.body.subst σ' = e :=
    (matchExprExtending_extends_and_subst_eq r.body e _ σ hm).2 σ' hext.1
  have ha : r.point.subst σ' = a := hext.2 σ' (Substitution.Extends.refl σ')
  intro env hF
  have hpt : eval I env a = eval I (σ'.inducedAssignment I env) r.point := by rw [← ha, eval_substitution]
  rw [hpt] at hF
  have hF' : ∀ᶠ v in 𝓝[≠] (eval I (σ'.inducedAssignment I env) r.point),
      Defined I (Function.update (σ'.inducedAssignment I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ'.apply n) := by
    obtain ⟨v, hv⟩ := hF.exists
    rw [← he] at hv
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).2.1 hv).2
  obtain ⟨hL, hT⟩ := hr (σ'.inducedAssignment I env) hF'
  refine ⟨?_, ?_⟩
  · rw [defined_substitution]
    refine ⟨hL, fun n hn => ?_⟩
    by_cases hnx : n = r.x
    · subst hnx; simp [Substitution.apply, hσ, Defined]
    · simp only [CalculusRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
      exact himg n ((hw.1.1.2 n hn).resolve_left hnx) hnx
  · rw [hpt, eval_substitution]
    have hfun : (fun v => eval I (Function.update env y v) e) =
        fun v => eval I (Function.update (σ'.inducedAssignment I env) r.x v) r.body := by
      funext v
      rw [← he]
      exact (eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).1
    rw [hfun]
    exact hT

/-- **Instantiation soundness for antiderivatives.** -/
theorem antiderivativeHolds_of_match {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (r : CalculusRule)
    (hw : r.wellFormed = true) (hr : AntiderivativeHolds I r.x r.body r.result) {y : String}
    {e : Expr} {σ : Substitution} (hm : matchExprExtending r.body e [(r.x, .var y)] = some σ)
    (hi : r.matchRespectsIndependence σ y = true) :
    AntiderivativeHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := bound_variable_notMem_varList_of_matchRespectsIndependence hw hi
  have hσ := find?_eq_var_of_matchAux hm
  have he : r.body.subst σ = e := (matchExprExtending_extends_and_subst_eq r.body e _ σ hm).2 σ (Substitution.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CalculusRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.inducedAssignment I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.inducedAssignment I env) t hF'
  refine ⟨?_, ?_⟩
  · filter_upwards [hG] with v hv
    exact (eval_and_defined_subst_of_rename_bound_variable I hσ hres env v).2.2 ⟨hv, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩
  · have hval : eval I (Function.update env y t) e =
        eval I (Function.update (σ.inducedAssignment I env) r.x t) r.body := by
      rw [← he]
      exact (eval_and_defined_subst_of_rename_bound_variable I hσ hb env t).1
    have hfun : (fun v => eval I (Function.update env y v) (r.result.subst σ)) =
        fun v => eval I (Function.update (σ.inducedAssignment I env) r.x v) r.result := by
      funext v
      exact (eval_and_defined_subst_of_rename_bound_variable I hσ hres env v).1
    rw [hval, hfun]
    exact hD

/-- **Instantiation soundness for conditional antiderivatives.**  The
conditions hold under the assignment induced by the match. -/
theorem antiderivativeHolds_of_match_of_conditions {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (r : CalculusRule)
    (hw : r.wellFormed = true) (hr : AntiderivativeHoldsUnderConditions I r.x r.conditions r.body r.result)
    {y : String}
    {e : Expr} {σ : Substitution} (hm : matchExprExtending r.body e [(r.x, .var y)] = some σ)
    (hi : r.matchRespectsIndependence σ y = true)
    (hdec : ∀ env : String → 𝕜, ∀ c ∈ r.conditions, c.Holds I (σ.inducedAssignment I env)) :
    AntiderivativeHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := bound_variable_notMem_varList_of_matchRespectsIndependence hw hi
  have hσ := find?_eq_var_of_matchAux hm
  have he : r.body.subst σ = e := (matchExprExtending_extends_and_subst_eq r.body e _ σ hm).2 σ (Substitution.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CalculusRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.inducedAssignment I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_and_defined_subst_of_rename_bound_variable I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.inducedAssignment I env) (hdec env) t hF'
  refine ⟨?_, ?_⟩
  · filter_upwards [hG] with v hv
    exact (eval_and_defined_subst_of_rename_bound_variable I hσ hres env v).2.2 ⟨hv, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩
  · have hval : eval I (Function.update env y t) e =
        eval I (Function.update (σ.inducedAssignment I env) r.x t) r.body := by
      rw [← he]
      exact (eval_and_defined_subst_of_rename_bound_variable I hσ hb env t).1
    have hfun : (fun v => eval I (Function.update env y v) (r.result.subst σ)) =
        fun v => eval I (Function.update (σ.inducedAssignment I env) r.x v) r.result := by
      funext v
      exact (eval_and_defined_subst_of_rename_bound_variable I hσ hres env v).1
    rw [hval, hfun]
    exact hD

/-- What a rewrite step means: the derivative, limit or antiderivative
statement for the input and the result. -/
@[no_expose] def IsCorrectRewriteStep {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) : CalculusTerm → CalculusTerm → Prop
  | .diff y e, .lam y' g => y = y' ∧ DerivativeHolds I y e g
  | .limit a y e, .val L => LimitHolds I y a e L
  | .integral y e, .lam y' g => y = y' ∧ AntiderivativeHolds I y e g
  | _, _ => False

/-- **Engine soundness.**  A step with a well-formed rule that holds in `I`
is correct in `I`.  A conditional antiderivative rule is applied only when its
substituted conditions are decided true (`CalculusRule.conditionsDecidedTrue`), which
implies them in an interpretation of characteristic zero ordering rational
values as ℚ does (`Condition.decide?_sound`). -/
theorem apply?_sound {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {r : CalculusRule}
    (hw : r.wellFormed = true) (hr : r.HoldsIn I) {t t' : CalculusTerm} (h : r.apply? t = some t') :
    IsCorrectRewriteStep I t t' := by
  cases t with
  | diff y e =>
    simp only [CalculusRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i hi
          simp only [Option.some.injEq] at h
          subst h
          simp only [CalculusRule.HoldsIn, hs] at hr
          simp only [Bool.and_eq_true] at hi
          refine ⟨rfl, derivativeHolds_of_match_of_conditions I r hw hr hm hi.1 fun env c hc => ?_⟩
          have hd := hi.2
          simp only [CalculusRule.conditionsDecidedTrue, List.all_eq_true, beq_iff_eq] at hd
          exact Condition.holds_of_holds_subst I env σ c (Condition.decide?_sound I hlt env _ (hd c hc))
        · cases h
      · cases h
    · cases h
  | limit a y e =>
    simp only [CalculusRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i σ' hp
          split at h
          · rename_i hi
            simp only [Option.some.injEq] at h
            subst h
            simp only [CalculusRule.HoldsIn, hs] at hr
            exact limitHolds_of_match I r hw hr hm hp hi
          · cases h
        · cases h
      · cases h
    · cases h
  | integral y e =>
    simp only [CalculusRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i hi
          simp only [Option.some.injEq] at h
          subst h
          simp only [CalculusRule.HoldsIn, hs] at hr
          simp only [Bool.and_eq_true] at hi
          refine ⟨rfl, antiderivativeHolds_of_match_of_conditions I r hw hr hm hi.1 fun env c hc => ?_⟩
          have hd := hi.2
          simp only [CalculusRule.conditionsDecidedTrue, List.all_eq_true, beq_iff_eq] at hd
          exact Condition.holds_of_holds_subst I env σ c (Condition.decide?_sound I hlt env _ (hd c hc))
        · cases h
      · cases h
    · cases h
  | lam _ _ => simp [CalculusRule.apply?] at h
  | val _ => simp [CalculusRule.apply?] at h

end OSR.Calculus
