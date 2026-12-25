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
theorem apply?_result {r : CRule} {t t' : CTerm} (h : r.apply? t = some t') (q : CRule) :
    q.apply? t' = none := by
  cases t with
  | diff y e =>
    simp only [CRule.apply?] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
      · cases h
    · cases h
  | limit a y e =>
    simp only [CRule.apply?] at h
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
    simp only [CRule.apply?] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
      · cases h
    · cases h
  | lam _ _ => simp [CRule.apply?] at h
  | val _ => simp [CRule.apply?] at h

theorem rewrite_none {t : CTerm} (hn : ∀ q : CRule, q.apply? t = none) :
    ∀ rules, rewrite rules t = none
  | [] => rfl
  | q :: qs => by simp [rewrite, hn q, rewrite_none hn qs]

theorem rewrite_some : ∀ (rules : List CRule) (t : CTerm) (s : String × CTerm),
    rewrite rules t = some s → ∃ q : CRule, q.apply? t = some s.2
  | [], _, _, h => by simp [rewrite] at h
  | r :: rs, t, s, h => by
    simp only [rewrite] at h
    split at h
    · rename_i t' ht
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨r, ht⟩
    · exact rewrite_some rs t s h

/-- **Termination.**  Normalization takes at most one step: no rule applies
to the result of a rule. -/
theorem rewrite_result (rules : List CRule) (t : CTerm) (s : String × CTerm)
    (h : rewrite rules t = some s) : rewrite rules s.2 = none := by
  obtain ⟨q, hq⟩ := rewrite_some rules t s h
  exact rewrite_none (apply?_result hq) _

section Instance

variable {α : Type} [Field α]

/-- Under a substitution that renames `x` to `y`, an expression whose other
variables are matched by terms not mentioning `y` evaluates as the original,
with `x` given the value `v` and the other variables their images. -/
theorem eval_rename (I : Interp α) {x y : String} {σ : Subst}
    (hσ : σ.find? x = some (.var y)) {e : Expr}
    (he : ∀ n ∈ e.varList, n = x ∨ y ∉ (σ.apply n).varList) (ρ : String → α) (v : α) :
    eval I (Function.update ρ y v) (e.subst σ) = eval I (Function.update (σ.env I ρ) x v) e ∧
      (Defined I (Function.update ρ y v) (e.subst σ) ↔
        Defined I (Function.update (σ.env I ρ) x v) e ∧
          ∀ n ∈ e.varList, n ≠ x → Defined I ρ (σ.apply n)) := by
  have hx : σ.apply x = .var y := by simp [Subst.apply, hσ]
  have himg : ∀ n ∈ e.varList, n ≠ x →
      (∀ m ∈ (σ.apply n).varList, Function.update ρ y v m = ρ m) := by
    intro n hn hnx m hm
    have hy : y ∉ (σ.apply n).varList := (he n hn).resolve_left hnx
    have : m ≠ y := fun h => hy (h ▸ hm)
    simp [Function.update_of_ne this]
  have henv : ∀ n ∈ e.varList,
      σ.env I (Function.update ρ y v) n = Function.update (σ.env I ρ) x v n := by
    intro n hn
    by_cases hnx : n = x
    · subst hnx; simp [Subst.env, hx, eval]
    · rw [Function.update_of_ne hnx]
      exact eval_congr I _ (himg n hn hnx)
  refine ⟨by rw [eval_subst]; exact eval_congr I e henv, ?_⟩
  rw [defined_subst, defined_congr I e henv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun n hn hnx => (defined_congr I _ (himg n hn hnx)).1 (h2 n hn)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun n hn => ?_⟩
    by_cases hnx : n = x
    · subst hnx; rw [hx]; trivial
    · exact (defined_congr I _ (himg n hn hnx)).2 (h2 n hn hnx)

end Instance

theorem matched_find {x y : String} {p e : Expr} {σ : Subst}
    (h : matchAux p e [(x, .var y)] = some σ) : σ.find? x = some (.var y) :=
  (matchAux_spec p e _ σ h).1 x _ (by simp [Subst.find?])

theorem indep_vars {r : CRule} (hw : r.wellFormed = true) {σ : Subst} {y : String}
    (hi : r.indepOk σ y = true) :
    (∀ n ∈ r.body.varList, n = r.x ∨ y ∉ (σ.apply n).varList) ∧
      (∀ n ∈ r.result.varList, n = r.x ∨ y ∉ (σ.apply n).varList) := by
  simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  simp only [CRule.indepOk, List.all_eq_true, decide_eq_true_eq] at hi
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
theorem deriv_instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : DerivHolds I r.x r.body r.result) {y : String} {e : Expr}
    {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true) :
    DerivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) t hF'
  refine ⟨(eval_rename I hσ hres env t).2.2 ⟨hG, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩, ?_⟩
  rw [(eval_rename I hσ hres env t).1]
  have hfun : (fun v => eval I (Function.update env y v) e) =
      fun v => eval I (Function.update (σ.env I env) r.x v) r.body := by
    funext v
    rw [← he]
    exact (eval_rename I hσ hb env v).1
  rw [hfun]
  exact hD

/-- `deriv_instance` for a rule with conditions, given that they hold for
every assignment of the instance. -/
theorem deriv_instance_under {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : DerivHoldsUnder I r.x r.conditions r.body r.result) {y : String} {e : Expr}
    {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true)
    (hdec : ∀ env : String → 𝕜, ∀ c ∈ r.conditions, c.Holds I (σ.env I env)) :
    DerivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) (hdec env) t hF'
  refine ⟨(eval_rename I hσ hres env t).2.2 ⟨hG, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩, ?_⟩
  rw [(eval_rename I hσ hres env t).1]
  have hfun : (fun v => eval I (Function.update env y v) e) =
      fun v => eval I (Function.update (σ.env I env) r.x v) r.body := by
    funext v
    rw [← he]
    exact (eval_rename I hσ hb env v).1
  rw [hfun]
  exact hD

/-- **Instantiation soundness for limits.** -/
theorem limit_instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : LimitHolds I r.x r.point r.body r.result) {y : String}
    {a e : Expr} {σ σ' : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hp : matchAux r.point a σ = some σ') (hi : r.indepOk σ' y = true) :
    LimitHolds I y a e (r.result.subst σ') := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hext := (matchAux_spec r.point a σ σ' hp)
  have hσ : σ'.find? r.x = some (.var y) := hext.1 _ _ (matched_find hm)
  have he : r.body.subst σ' = e :=
    (matchAux_spec r.body e _ σ hm).2 σ' hext.1
  have ha : r.point.subst σ' = a := hext.2 σ' (Subst.Extends.refl σ')
  intro env hF
  have hpt : eval I env a = eval I (σ'.env I env) r.point := by rw [← ha, eval_subst]
  rw [hpt] at hF
  have hF' : ∀ᶠ v in 𝓝[≠] (eval I (σ'.env I env) r.point),
      Defined I (Function.update (σ'.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ'.apply n) := by
    obtain ⟨v, hv⟩ := hF.exists
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).2
  obtain ⟨hL, hT⟩ := hr (σ'.env I env) hF'
  refine ⟨?_, ?_⟩
  · rw [defined_subst]
    refine ⟨hL, fun n hn => ?_⟩
    by_cases hnx : n = r.x
    · subst hnx; simp [Subst.apply, hσ, Defined]
    · simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
      exact himg n ((hw.1.1.2 n hn).resolve_left hnx) hnx
  · rw [hpt, eval_subst]
    have hfun : (fun v => eval I (Function.update env y v) e) =
        fun v => eval I (Function.update (σ'.env I env) r.x v) r.body := by
      funext v
      rw [← he]
      exact (eval_rename I hσ hb env v).1
    rw [hfun]
    exact hT

/-- **Instantiation soundness for antiderivatives.** -/
theorem antideriv_instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : AntiderivHolds I r.x r.body r.result) {y : String}
    {e : Expr} {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true) :
    AntiderivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) t hF'
  refine ⟨?_, ?_⟩
  · filter_upwards [hG] with v hv
    exact (eval_rename I hσ hres env v).2.2 ⟨hv, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩
  · have hval : eval I (Function.update env y t) e =
        eval I (Function.update (σ.env I env) r.x t) r.body := by
      rw [← he]
      exact (eval_rename I hσ hb env t).1
    have hfun : (fun v => eval I (Function.update env y v) (r.result.subst σ)) =
        fun v => eval I (Function.update (σ.env I env) r.x v) r.result := by
      funext v
      exact (eval_rename I hσ hres env v).1
    rw [hval, hfun]
    exact hD

/-- **Instantiation soundness for conditional antiderivatives.**  The
conditions hold under the assignment induced by the match. -/
theorem antideriv_instance_under {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : AntiderivHoldsUnder I r.x r.conditions r.body r.result)
    {y : String}
    {e : Expr} {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true)
    (hdec : ∀ env : String → 𝕜, ∀ c ∈ r.conditions, c.Holds I (σ.env I env)) :
    AntiderivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) (hdec env) t hF'
  refine ⟨?_, ?_⟩
  · filter_upwards [hG] with v hv
    exact (eval_rename I hσ hres env v).2.2 ⟨hv, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩
  · have hval : eval I (Function.update env y t) e =
        eval I (Function.update (σ.env I env) r.x t) r.body := by
      rw [← he]
      exact (eval_rename I hσ hb env t).1
    have hfun : (fun v => eval I (Function.update env y v) (r.result.subst σ)) =
        fun v => eval I (Function.update (σ.env I env) r.x v) r.result := by
      funext v
      exact (eval_rename I hσ hres env v).1
    rw [hval, hfun]
    exact hD

/-- What a rewrite step means: the derivative, limit or antiderivative
statement for the input and the result. -/
@[no_expose] def Correct {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) : CTerm → CTerm → Prop
  | .diff y e, .lam y' g => y = y' ∧ DerivHolds I y e g
  | .limit a y e, .val L => LimitHolds I y a e L
  | .integral y e, .lam y' g => y = y' ∧ AntiderivHolds I y e g
  | _, _ => False

/-- **Engine soundness.**  A step with a well-formed rule that holds in `I`
is correct in `I`.  A conditional antiderivative rule is applied only when its
substituted conditions are decided true (`CRule.conditionsDecided`), which
implies them in an interpretation of characteristic zero ordering rational
values as ℚ does (`Cond.decide?_sound`). -/
theorem apply?_sound {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {r : CRule}
    (hw : r.wellFormed = true) (hr : r.HoldsIn I) {t t' : CTerm} (h : r.apply? t = some t') :
    Correct I t t' := by
  cases t with
  | diff y e =>
    simp only [CRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i hi
          simp only [Option.some.injEq] at h
          subst h
          simp only [CRule.HoldsIn, hs] at hr
          simp only [Bool.and_eq_true] at hi
          refine ⟨rfl, deriv_instance_under I r hw hr hm hi.1 fun env c hc => ?_⟩
          have hd := hi.2
          simp only [CRule.conditionsDecided, List.all_eq_true, beq_iff_eq] at hd
          exact Cond.holds_subst I env σ c (Cond.decide?_sound I hlt env _ (hd c hc))
        · cases h
      · cases h
    · cases h
  | limit a y e =>
    simp only [CRule.apply?] at h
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
            simp only [CRule.HoldsIn, hs] at hr
            exact limit_instance I r hw hr hm hp hi
          · cases h
        · cases h
      · cases h
    · cases h
  | integral y e =>
    simp only [CRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i hi
          simp only [Option.some.injEq] at h
          subst h
          simp only [CRule.HoldsIn, hs] at hr
          simp only [Bool.and_eq_true] at hi
          refine ⟨rfl, antideriv_instance_under I r hw hr hm hi.1 fun env c hc => ?_⟩
          have hd := hi.2
          simp only [CRule.conditionsDecided, List.all_eq_true, beq_iff_eq] at hd
          exact Cond.holds_subst I env σ c (Cond.decide?_sound I hlt env _ (hd c hc))
        · cases h
      · cases h
    · cases h
  | lam _ _ => simp [CRule.apply?] at h
  | val _ => simp [CRule.apply?] at h

end OSR.Calculus
