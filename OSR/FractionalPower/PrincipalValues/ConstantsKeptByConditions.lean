module

public import OSR.FractionalPower.PrincipalValues.InverseFunctionsOfConstants
public import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts
public import OSR.Heads.OffCutComplex
import OSR.Toolkit.ConditionWeakening

@[expose] public section

/-!
# Rules whose conditions keep every constant off its cut

A rule with principal values follows from the older statement if its conditions name each constant that has a cut:
`CalculusRule.keepsConstants` looks for them, and `by decide` proves it.  The condition is the weakest that does so:

* for `√c`: `c = 0`, or `c` is off the cut;
* for `c^p`: `p` is an integer, or `c` is off the cut;
* for an inverse function other than `ln`: its cut terms are off the cut, such as `1 - c²` for `arcsin c` (`UnaryOperation.cutTerms`).

A constant that only the result has needs no condition: the older statement says that it has a value.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Heads Filter Topology

/-- The condition says that the constant `a` is off the cut. -/
def _root_.OSR.Condition.isOffCut (a : Expr) : Condition → Bool
  | .pred s _ (.cons b .nil) .nil => decide (s = offCutComplexSymbol) && decide (b = a)
  | _ => false

/-- The condition says that `√a` has a value off the cut. -/
def _root_.OSR.Condition.keepsRadicand (a : Expr) : Condition → Bool
  | .or (.eq b (.int 0)) c => decide (b = a) && c.isOffCut a
  | c => c.isOffCut a

/-- The condition says that `a^p` has a value off the cut, if it has one at all. -/
def _root_.OSR.Condition.keepsPower (a p : Expr) : Condition → Bool
  | .or (.int q) c => decide (q = p) && c.isOffCut a
  | c => c.isOffCut a

/-- The conditions `cs` keep every constant in the expression off its cut. -/
def _root_.OSR.Expr.isKeptBy (cs : List Condition) (varying : List String) : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 o a => a.isKeptBy cs varying && (a.variesWith varying || (o.cutTerms a).all fun q => cs.any (Condition.isOffCut q))
  | .head _ a | .fn _ a | .bind _ _ _ a => a.isKeptBy cs varying
  | .app2 .root a b => a.isKeptBy cs varying && b.isKeptBy cs varying &&
      (a.variesWith varying || a.isPositiveInteger || cs.any (Condition.keepsRadicand a))
  | .app2 _ a b | .cons a b => a.isKeptBy cs varying && b.isKeptBy cs varying
  | .pow a p => a.isKeptBy cs varying && p.isKeptBy cs varying &&
      (a.variesWith varying || a.isPositiveInteger || p.isIntegerTerm || cs.any (Condition.isOffCut a) ||
        (!p.variesWith varying && cs.any (Condition.keepsPower a p)))

/-- `Expr.isKeptBy` for the terms of a condition. -/
def _root_.OSR.Condition.isKeptBy (cs : List Condition) : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => a.isKeptBy cs [] && b.isKeptBy cs []
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.isKeptBy cs []
  | .pred _ x b a => b.isKeptBy cs [x] && a.isKeptBy cs []
  | .or c d => c.isKeptBy cs && d.isKeptBy cs

/-- The rule is no limit, and its conditions keep every constant of the integrand, the cuts, the excluded points, and
the conditions off its cut. -/
def _root_.OSR.Calculus.CalculusRule.keepsConstants (r : CalculusRule) : Bool :=
  !decide (r.shape = .limit) && r.conditions.all (Condition.isKeptBy r.conditions) &&
    Expr.isKeptBy r.conditions r.varyingVariables r.body &&
    Expr.isKeptBy r.conditions r.varyingVariables (undefinedOnBranchCutsOf r.body r.offCutComplex) &&
    Expr.isKeptBy r.conditions r.varyingVariables (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded)

/-- The conditions `cs` hold with principal values, and `osr1#off_cut_complex` has its meaning. -/
structure ConditionsHoldForConstants (E : HeadInterpretation ℂ) (env : String → ℂ) (cs : List Condition) : Prop where
  meaning : E.GivesMeaning offCutComplexSymbol offCutComplexMeaning
  hold : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) .complex env c

section

variable {E : HeadInterpretation ℂ} {env : String → ℂ} {cs : List Condition}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem mem_slitPlane_of_isOffCut (hE : E.GivesMeaning offCutComplexSymbol offCutComplexMeaning) {a : Expr} :
    ∀ {c : Condition}, c.isOffCut a = true → ConditionHoldsWithPrincipalValues J Q .complex env c → evalWithPowers J Q env a ∈ Complex.slitPlane
  | .pred s x (.cons b .nil) .nil, hc, h => by
    simp only [Condition.isOffCut, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have h := (hE _ _).1 h.2.2 (env x)
    simp only [evalBodiesOffCuts, Function.update_eq_self] at h
    exact h.2

theorem ConditionsHoldForConstants.isOffCut (H : ConditionsHoldForConstants E env cs) {a : Expr} (h : cs.any (Condition.isOffCut a) = true) :
    evalWithPowers J Q env a ∈ Complex.slitPlane := by
  obtain ⟨c, hm, hc⟩ := List.any_eq_true.1 h
  exact mem_slitPlane_of_isOffCut H.meaning hc (H.hold c hm)

theorem ConditionsHoldForConstants.radicand (H : ConditionsHoldForConstants E env cs) {a : Expr} (h : cs.any (Condition.keepsRadicand a) = true) :
    evalWithPowers J Q env a ∈ Complex.slitPlane ∨ evalWithPowers J Q env a = 0 := by
  obtain ⟨c, hm, hc⟩ := List.any_eq_true.1 h
  have hh := H.hold c hm
  unfold Condition.keepsRadicand at hc
  split at hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact hh.elim (fun h => .inr (by simpa [evalWithPowers] using h.2.2)) fun h => .inl (mem_slitPlane_of_isOffCut H.meaning hc h)
  · exact .inl (mem_slitPlane_of_isOffCut H.meaning hc hh)

theorem ConditionsHoldForConstants.power (H : ConditionsHoldForConstants E env cs) {a p : Expr} (h : cs.any (Condition.keepsPower a p) = true) :
    evalWithPowers J Q env a ∈ Complex.slitPlane ∨ ∃ k : ℤ, evalWithPowers J Q env p = k := by
  obtain ⟨c, hm, hc⟩ := List.any_eq_true.1 h
  have hh := H.hold c hm
  unfold Condition.keepsPower at hc
  split at hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact hh.elim (fun h => .inr (h.2.imp fun k hk => (FieldInterpretation.toInt?_eq _ _ _).1 hk))
      fun h => .inl (mem_slitPlane_of_isOffCut H.meaning hc h)
  · exact .inl (mem_slitPlane_of_isOffCut H.meaning hc hh)

theorem evalWithPowers_eq_of_not_variesWith {varying : List String} {ρ : String → ℂ} (hρ : ∀ n, n ∉ varying → ρ n = env n) {q : Expr}
    (hv : q.variesWith varying = false) : evalWithPowers J Q ρ q = evalWithPowers J Q env q :=
  (OSR.Toolkit.evalWithPowers_and_definedWithPowers_congr J Q q fun n hn => hρ n fun hm => by
    simp only [Expr.variesWith, List.any_eq_false] at hv
    exact hv n hn (by simpa using hm)).1.1

/-- Where the conditions hold, an expression whose constants they keep has a value off all cuts. -/
theorem definedWithPowers_of_isKeptBy (H : ConditionsHoldForConstants E env cs) {varying : List String} {ρ : String → ℂ}
    (hρ : ∀ n, n ∉ varying → ρ n = env n) (e : Expr) : e.isKeptBy cs varying = true →
      (HasValueOffCuts J Q .complex varying ρ e → DefinedWithPowers J Q ρ e) ∧
      (ArgumentsHaveValuesOffCuts J Q .complex varying ρ e → DefinedArgumentsWithPowers J Q ρ e) := by
  have L := PrincipalValueLaws.complexWithHeads E
  induction e with
  | var | int | const | nil => simp [DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro h
    simp only [Expr.isKeptBy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    have ha := (ih h.1).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases hv : a.variesWith varying
    · have ho : IsOffFunctionCut J o (evalWithPowers J Q ρ a) := isOffFunctionCut_iff_cutTerms.2 fun q hq => by
        rw [evalWithPowers_eq_of_not_variesWith hρ ((variesWith_of_mem_cutTerms hq).trans hv)]
        exact H.isOffCut (h.2.resolve_left (by simp [hv]) q hq)
      cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, hv] <;> first
        | exact ha
        | exact And.imp_left ha
        | exact And.imp ha fun _ => ho
        | exact And.imp ha fun _ => ho rfl
        | exact And.imp ha (L.fn_of_not_isUndefinedOnCut _ _ rfl)
    · cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, hv] <;> first | exact ha | exact And.imp_left ha
  | app2 o a b iha ihb =>
    intro h
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root =>
      simp only [Expr.isKeptBy, Bool.and_eq_true, Bool.or_eq_true] at h
      simp only [HasValueOffCuts, DefinedWithPowers]
      refine And.imp (iha h.1.1).1 (And.imp (ihb h.1.2).1 fun h2 => ?_)
      cases hc : a.variesWith varying with
      | true => simpa only [hc] using h2
      | false =>
        simp only [hc] at h2
        by_cases hp : a.isPositiveInteger = true
        · obtain ⟨k, hk, he⟩ := exists_pos_of_isPositiveInteger (I := J) (P := Q) (env := ρ) hp
          rw [he] at h2 ⊢
          exact L.root_of_pos k _ hk h2
        · refine ⟨h2, ?_⟩
          rw [evalWithPowers_eq_of_not_variesWith hρ hc]
          exact H.radicand (h.2.resolve_left (by simp [hc, hp]))
    | _ =>
      simp only [Expr.isKeptBy, Bool.and_eq_true] at h
      simp only [HasValueOffCuts, DefinedWithPowers]
      first | exact And.imp (iha h.1).1 (ihb h.2).1 | exact And.imp (iha h.1).1 (And.imp_left (ihb h.2).1)
  | pow a p iha ihp =>
    intro h
    simp only [Expr.isKeptBy, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, DefinedWithPowers]
    refine And.imp (iha h.1.1).1 (And.imp (ihp h.1.2).1 (Or.imp_right fun h0 => ?_))
    cases hc : a.variesWith varying with
    | true => simpa only [hc] using h0
    | false =>
      simp only [hc] at h0
      by_cases hp : a.isPositiveInteger = true
      · obtain ⟨k, hk, he⟩ := exists_pos_of_isPositiveInteger (I := J) (P := Q) (env := ρ) hp
        rw [he]
        exact L.pow_of_pos k _ hk
      · by_cases hi : p.isIntegerTerm = true
        · obtain ⟨k, hk⟩ := exists_evalWithPowers_eq_intCast (I := J) (P := Q) (env := ρ) hi
          rw [hk] at h0 ⊢
          exact L.pow_int _ k h0
        · have h2 := h.2
          simp only [hc, hp, hi, Bool.false_eq_true, false_or] at h2
          rcases h2 with h2 | ⟨hpv, h2⟩
          · exact .inl (by rw [evalWithPowers_eq_of_not_variesWith hρ hc]; exact H.isOffCut h2)
          · rcases H.power h2 with h3 | ⟨k, hk⟩
            · exact .inl (by rw [evalWithPowers_eq_of_not_variesWith hρ hc]; exact h3)
            · rw [evalWithPowers_eq_of_not_variesWith hρ hpv, hk] at h0 ⊢
              exact L.pow_int _ k h0
  | cons a b iha ihb =>
    intro h
    simp only [Expr.isKeptBy, Bool.and_eq_true] at h
    exact ⟨by simp [HasValueOffCuts], by
      simp only [ArgumentsHaveValuesOffCuts, DefinedArgumentsWithPowers]; exact And.imp (iha h.1).1 (ihb h.2).2⟩
  | head s a ih | fn s a ih =>
    intro h
    exact ⟨by simp only [HasValueOffCuts, DefinedWithPowers]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩
  | bind s x b a _ ih =>
    intro h
    exact ⟨by simp only [HasValueOffCuts, DefinedWithPowers]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩

theorem isKeptBy_of_mem_elements {varying : List String} : ∀ {b e : Expr}, e ∈ b.elements → b.isKeptBy cs varying = true → e.isKeptBy cs varying = true
  | .cons a b, e, he, h => by
    simp only [Expr.isKeptBy, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact isKeptBy_of_mem_elements he h.2
  | .var _, _, he, _ | .int _, _, he, _ | .const _, _, he, _ | .app1 _ _, _, he, _ | .app2 _ _ _, _, he, _ | .pow _ _, _, he, _ | .nil, _, he, _
  | .head _ _, _, he, _ | .fn _ _, _, he, _ | .bind _ _ _ _, _, he, _ => by cases he

theorem conditionHoldsWithPowers_of_isKeptBy (H : ConditionsHoldForConstants E env cs) : ∀ {c : Condition}, c.isKeptBy cs = true →
    ConditionHoldsWithPrincipalValues J Q .complex env c → ConditionHoldsWithPowers J Q env c
  | .or _ _, h, hc => by
    simp only [Condition.isKeptBy, Bool.and_eq_true] at h
    exact hc.imp (conditionHoldsWithPowers_of_isKeptBy H h.1) (conditionHoldsWithPowers_of_isKeptBy H h.2)
  | .ne a b, h, hc | .gt a b, h, hc | .eq a b, h, hc | .ge a b, h, hc => by
    simp only [Condition.isKeptBy, Bool.and_eq_true] at h
    exact ⟨(definedWithPowers_of_isKeptBy H (fun _ _ => rfl) a h.1).1 hc.1, (definedWithPowers_of_isKeptBy H (fun _ _ => rfl) b h.2).1 hc.2.1, hc.2.2⟩
  | .int a, h, hc | .nint a, h, hc | .rat a, h, hc | .nrat a, h, hc => ⟨(definedWithPowers_of_isKeptBy H (fun _ _ => rfl) a h).1 hc.1, hc.2⟩
  | .defined a, h, hc => (definedWithPowers_of_isKeptBy H (fun _ _ => rfl) a h).1 hc
  | .pred _ x b a, h, hc => by
    simp only [Condition.isKeptBy, Bool.and_eq_true] at h
    have hb := evalBodiesOffCuts_eq (I := J) (P := Q) (V := .complex) (env := env) (env' := env) (x := x) (b := b) fun e he v =>
      ⟨rfl, (definedWithPowers_of_isKeptBy H (fun n hn => Function.update_of_ne (by simpa using hn) _ _) e (isKeptBy_of_mem_elements he h.1)).1,
        hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads E) _⟩
    simp only [ConditionHoldsWithPrincipalValues, hb.1, hb.2] at hc
    exact ⟨(definedWithPowers_of_isKeptBy H (fun _ _ => rfl) a h.2).2 hc.1, hc.2⟩

end

/-- **A rule with principal values whose conditions keep its constants off their cuts.** -/
theorem holdsForAllExponentsWithHeads_of_keepsConstants {r : CalculusRule} {hs : List HeadSemantics} (hr : r.keepsConstants = true)
    (hm : offCutComplex ∈ hs) (h : r.HoldsOffAllCutsWithHeads hs .complex) : r.HoldsForAllExponentsWithHeads hs .complex := by
  simp only [CalculusRule.keepsConstants, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr
  obtain ⟨⟨⟨⟨hs, hk⟩, b1⟩, b2⟩, b3⟩ := hr
  refine ⟨h.1, fun E hE => ?_⟩
  have L := PrincipalValueLaws.complexWithHeads E
  have H : ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex env c) →
      ConditionsHoldForConstants E env r.conditions := fun _ hc => ⟨hE offCutComplex hm _ rfl, hc⟩
  have hc' : ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex env c) →
      ∀ c ∈ r.conditions, ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) env c := fun env hc c hm =>
    conditionHoldsWithPowers_of_isKeptBy (H env hc) (List.all_eq_true.1 hk c hm) (hc c hm)
  have hρ : ∀ (env : String → ℂ) (v : ℂ), ∀ n, n ∉ r.varyingVariables → Function.update env r.x v n = env n := fun env v n hn =>
    Function.update_of_ne (fun h => hn (by simp [CalculusRule.varyingVariables, h])) _ _
  obtain ⟨h1, h2, h3⟩ := holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)
  refine ⟨fun hn env hc t ht => ?_, fun env hc t ht e he => ?_, holdsOnDomain_mono_of_conditions hs
    (fun env hc v => (definedWithPowers_of_isKeptBy (H env hc) (hρ env v) _ b3).1) hc'
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _) h3⟩
  · exact (h1 hn env (hc' env hc) t (ht.mono fun v => (definedWithPowers_of_isKeptBy (H env hc) (hρ env v) _ b1).1)).mono
      fun _ h => h.mono fun _ => hasValueOffCuts_of_definedWithPowers L _
  · exact (h2 env (hc' env hc) t (ht.mono fun v => (definedWithPowers_of_isKeptBy (H env hc) (hρ env v) _ b2).1) e he).mono
      fun _ => And.imp_left (hasValueOffCuts_of_definedWithPowers L _)

/-- **The rule with further conditions.**  If the conditions `cs` in front keep the constants off their cuts, the older theorem of the
rule `s` without them gives the rule with principal values. -/
theorem holdsForAllExponentsWithHeads_of_further_conditions {r : CalculusRule} {hs : List HeadSemantics} (cs : List Condition)
    (hc : (cs.all fun c => r.conditions.any fun d => decide (d = c)) = true) (hn : ∀ h ∈ hs, h.sym ≠ offCutComplexSymbol)
    (hr : r.keepsConstants = true) (h : CalculusRule.HoldsOffAllCutsWithHeads hs {r with conditions := cs} .complex) :
    r.HoldsForAllExponentsWithHeads (offCutComplex :: hs) .complex := by
  refine holdsForAllExponentsWithHeads_of_keepsConstants hr (by simp) (CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (fun E _ env hh c hm => ?_) ⟨⟨by simpa [offCutComplex, List.mem_map] using ⟨fun g hg => hn g hg, h.1.1⟩, ?_⟩,
      fun E hE => h.2 E fun g hg => hE g (List.mem_cons_of_mem _ hg)⟩)
  · obtain ⟨d, hd, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc c hm)
    exact of_decide_eq_true he ▸ hh d hd
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · rfl
    · exact h.1.2 g hg

end OSR.FractionalPower
