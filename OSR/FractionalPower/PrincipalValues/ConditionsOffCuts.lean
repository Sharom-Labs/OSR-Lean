module

public import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Heads.OffCutComplex
public import OSR.Toolkit.ConditionWeakening

@[expose] public section

/-!
# Conditions that a constant is off the cut

The older statement reads the condition `defined(√c)` as "`c` is off the cut".  With principal values `√c` has a value
at a negative `c` too, so a rule that needs `c` off the cut says so (`Condition.offCutComplex`).  Over ℂ, a proof for the
condition `defined(√c)` in the older statement gives the rule with the new condition.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Heads

/-- An exponent that has a value for every choice of the parameters. -/
def _root_.OSR.Expr.isSimpleExponent : Expr → Bool
  | .var _ | .int _ => true
  | .app2 .div a (.int k) => a.isSimpleExponent && decide (k ≠ 0)
  | .app2 .mul a b | .app2 .add a b => a.isSimpleExponent && b.isSimpleExponent
  | .pow (.int k) (.int _) => decide (k ≠ 0)
  | _ => false

/-- `c` says that a constant is off the cut, and `d` that its root or power has a value (or that its root is not 0). -/
def _root_.OSR.Condition.impliesPowerIsDefined : Condition → Condition → Bool
  | .or a b, .or c d => a.impliesPowerIsDefined c && b.impliesPowerIsDefined d
  | .pred s _ (.cons c .nil) .nil, .defined (.pow b p) => decide (s = offCutComplexSymbol) && decide (c = b) && p.isSimpleExponent
  | .pred s _ (.cons c .nil) .nil, .defined (.app2 .root b (.int 2)) => decide (s = offCutComplexSymbol) && decide (c = b)
  | .pred s _ (.cons c .nil) .nil, .ne (.app2 .root b (.int 2)) (.int 0) => decide (s = offCutComplexSymbol) && decide (c = b)
  | a, b => decide (a = b)

section

variable {E : HeadInterpretation ℂ} {env : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

private theorem intValue?_two : intValue? ((2 : ℤ) : ℂ) = some 2 := (FieldInterpretation.complex.toInt?_eq _ _).2 rfl

theorem definedWithPowers_of_isSimpleExponent : ∀ {p : Expr}, p.isSimpleExponent = true → DefinedWithPowers J Q env p
  | .var _, _ | .int _, _ => trivial
  | .app2 .div a (.int k), h => by
    simp only [Expr.isSimpleExponent, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨definedWithPowers_of_isSimpleExponent h.1, trivial, by simpa [evalWithPowers] using h.2⟩
  | .app2 .mul a b, h | .app2 .add a b, h => by
    simp only [Expr.isSimpleExponent, Bool.and_eq_true] at h
    exact ⟨definedWithPowers_of_isSimpleExponent h.1, definedWithPowers_of_isSimpleExponent h.2⟩
  | .pow (.int k) (.int n), h => by
    simp only [Expr.isSimpleExponent, decide_eq_true_eq] at h
    exact ⟨trivial, trivial, .inr (.inr ⟨by simpa [evalWithPowers] using h, n, by simp [evalWithPowers]⟩)⟩

theorem off_cut_of_offCutComplex (hE : E.GivesMeaning offCutComplexSymbol offCutComplexMeaning) {x : String} {c : Expr}
    (h : ConditionHoldsWithPowers J Q env (.pred offCutComplexSymbol x (.cons c .nil) .nil)) :
    DefinedWithPowers J Q env c ∧ evalWithPowers J Q env c ∈ Complex.slitPlane := by
  have h := (hE _ _).1 h.2.2 (env x)
  simpa only [evalBodiesAsFunctionsWithPowers, Function.update_eq_self] using h

theorem conditionHoldsWithPowers_of_impliesPowerIsDefined (hE : E.GivesMeaning offCutComplexSymbol offCutComplexMeaning) :
    ∀ (c d : Condition), c.impliesPowerIsDefined d = true → ConditionHoldsWithPowers J Q env c → ConditionHoldsWithPowers J Q env d := by
  intro c d hcd h
  induction c, d using Condition.impliesPowerIsDefined.induct with
  | case1 a b c d iha ihb =>
    simp only [Condition.impliesPowerIsDefined, Bool.and_eq_true] at hcd
    exact h.imp (iha hcd.1) (ihb hcd.2)
  | case2 s x c b p =>
    simp only [Condition.impliesPowerIsDefined, Bool.and_eq_true, decide_eq_true_eq] at hcd
    obtain ⟨⟨rfl, rfl⟩, hp⟩ := hcd
    obtain ⟨h1, h2⟩ := off_cut_of_offCutComplex hE h
    exact ⟨h1, definedWithPowers_of_isSimpleExponent hp, .inr (.inl h2)⟩
  | case3 s x c b =>
    simp only [Condition.impliesPowerIsDefined, Bool.and_eq_true, decide_eq_true_eq] at hcd
    obtain ⟨rfl, rfl⟩ := hcd
    obtain ⟨h1, h2⟩ := off_cut_of_offCutComplex hE h
    exact ⟨h1, trivial, intValue?_two, .inl h2⟩
  | case4 s x c b =>
    simp only [Condition.impliesPowerIsDefined, Bool.and_eq_true, decide_eq_true_eq] at hcd
    obtain ⟨rfl, rfl⟩ := hcd
    obtain ⟨h1, h2⟩ := off_cut_of_offCutComplex hE h
    refine ⟨⟨h1, trivial, intValue?_two, .inl h2⟩, trivial, ?_⟩
    have h0 := Complex.slitPlane_ne_zero h2
    show _ ^ _ ≠ ((0 : ℤ) : ℂ)
    rw [Int.cast_zero, Ne, Complex.cpow_eq_zero_iff]
    exact fun h => h0 h.1
  | case5 a b h1 h2 h3 h4 =>
    unfold Condition.impliesPowerIsDefined at hcd
    split at hcd
    · exact (h1 _ _ _ _ rfl rfl).elim
    · exact (h2 _ _ _ _ _ rfl rfl).elim
    · exact (h3 _ _ _ _ rfl rfl).elim
    · exact (h4 _ _ _ _ rfl rfl).elim
    · obtain rfl := of_decide_eq_true hcd; exact h

end

/-- **A condition that a constant is off the cut.**  Over ℂ, a proof of the older statement for conditions `cs`, some of
which say that a root or a power of a constant has a value, gives the rule whose conditions say that the constant is
off the cut. -/
theorem holdsForAllExponentsWithHeads_of_constants_off_cut {r : CalculusRule} {hs : List HeadSemantics} {cs : List Condition}
    (hc : (cs.all fun d => r.conditions.any fun c => c.impliesPowerIsDefined d) = true) (hn : ∀ h ∈ hs, h.sym ≠ offCutComplexSymbol)
    (h : CalculusRule.HoldsForAllExponentsWithHeads hs {r with conditions := cs} .complex) :
    r.HoldsForAllExponentsWithHeads (offCutComplex :: hs) .complex := by
  have key : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex (offCutComplex :: hs) →
      ConditionsImply _ (PowerExtension.complexWithHeads E) r.conditions cs := fun E hE env hr d hd => by
    obtain ⟨c, hm, hcd⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc d hd)
    exact conditionHoldsWithPowers_of_impliesPowerIsDefined (hE offCutComplex (by simp) _ rfl) c d hcd (hr c hm)
  refine CalculusRule.HoldsForAllExponentsWithHeads.complex_of_implied_conditions key
    ⟨⟨by simpa [offCutComplex, List.mem_map] using ⟨fun g hg => hn g hg, h.1.1⟩, ?_⟩, fun E hE => h.2 E fun g hg => hE g (List.mem_cons_of_mem _ hg)⟩
  intro g hg
  rcases List.mem_cons.1 hg with rfl | hg
  · rfl
  · exact h.1.2 g hg

end OSR.FractionalPower
