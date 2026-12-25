module

public import OSR.Core.Logic
public import OSR.LogicOps
import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# Boolean expressions and their reference rewriter

Quantified Boolean formulas over the `logic1` connectives and the `quant1`
quantifiers, interpreted in `Bool`: a quantifier ranges over the truth values.
Every connective is total, so a rule states equality of truth values
(`BooleanRule.Holds`), with no definedness side condition.

Bound variables make naive substitution unsound (capture), so rule
statements are higher order: a pattern metavariable denotes an arbitrary
function of the whole assignment (`evalM`), and the statement holds for every
renaming of the rule's bound variables (`BooleanExpression.renameBoundVariables`).  Instantiating a
rule then needs no freshness condition (`eval_substitution`).

The rewriter mirrors `OSR/Rewrite.lean` (syntactic, non-linear matching;
outermost-leftmost strategy) and is proved sound (`normalize_sound`).
Termination is proved with monotone weights (`BasicWeight`), and the export
is faithful at the OpenMath object level (`decode_toOM`).
-/

namespace OSR.Logic

open OSR

/-- Update an assignment. -/
def updateAssignment (ρ : String → Bool) (x : String) (v : Bool) : String → Bool :=
  fun n => if n = x then v else ρ n

/-- The Lean function interpreting a connective (see the registry). -/
def BooleanOperator.eval : BooleanOperator → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .implies, a, b => OSR.Logic.implies a b
  | .equivalent, a, b => OSR.Logic.equivalent a b
  | .nand, a, b => OSR.Logic.nand a b
  | .nor, a, b => OSR.Logic.nor a b
  | .xor, a, b => Bool.xor a b
  | .xnor, a, b => OSR.Logic.xnor a b

namespace BooleanExpression

/-- Truth value where each variable `n` denotes the function `I n` of the
assignment (a pattern metavariable). -/
def evalWithMetavariables (I : String → (String → Bool) → Bool) (ρ : String → Bool) : BooleanExpression → Bool
  | .var n => I n ρ
  | .tt => true
  | .ff => false
  | .not a => !(a.evalWithMetavariables I ρ)
  | .bin o a b => o.eval (a.evalWithMetavariables I ρ) (b.evalWithMetavariables I ρ)
  | .all x b => holdsForTrueAndFalse fun v => b.evalWithMetavariables I (updateAssignment ρ x v)
  | .ex x b => existsBool fun v => b.evalWithMetavariables I (updateAssignment ρ x v)

/-- Truth value of a formula under an assignment of its variables. -/
def eval (ρ : String → Bool) (e : BooleanExpression) : Bool := e.evalWithMetavariables (fun n ρ' => ρ' n) ρ

end BooleanExpression

/-! ## Decoding by symbol identity -/

theorem decodeBOp_symbol : ∀ o : BooleanOperator, decodeBOp o.symbol = some o := by
  intro o; cases o <;> decide

/-- **Faithfulness of the exporter.** -/
theorem decodeFormula_toOpenMath : ∀ e : BooleanExpression, decodeFormula e.toOpenMath = some e
  | .var _ => rfl
  | .tt => by decide
  | .ff => by decide
  | .not a => by simp [BooleanExpression.toOpenMath, decodeFormula, decodeFormula_toOpenMath a]
  | .bin o a b => by simp [BooleanExpression.toOpenMath, decodeFormula, decodeBOp_symbol, decodeFormula_toOpenMath a, decodeFormula_toOpenMath b]
  | .all x b => by simp [BooleanExpression.toOpenMath, decodeFormula, decodeFormula_toOpenMath b]
  | .ex x b => by simp [BooleanExpression.toOpenMath, decodeFormula, decodeFormula_toOpenMath b, forallSymbol, existsSymbol]

/-! ## Rules -/

/-- The certified statement: both sides have the same truth value for every
renaming of the bound variables, every meaning of the metavariables (any
function of the assignment) and every assignment. -/
def BooleanRule.Holds (r : BooleanRule) : Prop :=
  ∀ (ν : String → String) (I : String → (String → Bool) → Bool) (ρ : String → Bool),
    (∀ q ∈ r.independent, ∀ (ρ' : String → Bool) (v : Bool),
      I q.1 (updateAssignment ρ' (ν q.2) v) = I q.1 ρ') →
    (r.lhs.renameBoundVariables ν).evalWithMetavariables I ρ = (r.rhs.renameBoundVariables ν).evalWithMetavariables I ρ

theorem updateAssignment_same (ρ : String → Bool) (y : String) (v w : Bool) :
    updateAssignment (updateAssignment ρ y v) y w = updateAssignment ρ y w := by
  funext n; simp only [updateAssignment]; split <;> rfl

theorem updateAssignment_comm (ρ : String → Bool) {x y : String} (h : x ≠ y) (v w : Bool) :
    updateAssignment (updateAssignment ρ y v) x w = updateAssignment (updateAssignment ρ x w) y v := by
  funext n; simp only [updateAssignment]; split <;> split <;> simp_all

/-- A formula does not depend on a variable that is not free in it. -/
theorem eval_updateAssignment_of_not_free (y : String) (v : Bool) :
    ∀ (e : BooleanExpression) (ρ : String → Bool), y ∉ e.free → e.eval (updateAssignment ρ y v) = e.eval ρ
  | .var n, ρ, h => by
    simp only [BooleanExpression.free, List.mem_singleton] at h
    simp [BooleanExpression.eval, BooleanExpression.evalWithMetavariables, updateAssignment, Ne.symm h]
  | .tt, _, _ => rfl
  | .ff, _, _ => rfl
  | .not a, ρ, h => by
    have := eval_updateAssignment_of_not_free y v a ρ (by simpa [BooleanExpression.free] using h)
    simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables] at this ⊢
    rw [this]
  | .bin o a b, ρ, h => by
    simp only [BooleanExpression.free, List.mem_append, not_or] at h
    have ha := eval_updateAssignment_of_not_free y v a ρ h.1
    have hb := eval_updateAssignment_of_not_free y v b ρ h.2
    simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables] at ha hb ⊢
    rw [ha, hb]
  | .all x b, ρ, h => by
    simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables]
    congr 1
    funext w
    by_cases hxy : x = y
    · subst hxy; rw [updateAssignment_same]
    · rw [updateAssignment_comm ρ hxy]
      have hb : y ∉ b.free := by
        intro hm; exact h (by simp [BooleanExpression.free, hm, Ne.symm hxy])
      exact eval_updateAssignment_of_not_free y v b (updateAssignment ρ x w) hb
  | .ex x b, ρ, h => by
    simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables]
    congr 1
    funext w
    by_cases hxy : x = y
    · subst hxy; rw [updateAssignment_same]
    · rw [updateAssignment_comm ρ hxy]
      have hb : y ∉ b.free := by
        intro hm; exact h (by simp [BooleanExpression.free, hm, Ne.symm hxy])
      exact eval_updateAssignment_of_not_free y v b (updateAssignment ρ x w) hb

/-! ## Matching and substitution -/

namespace BooleanSubstitution

def Extends (σ τ : BooleanSubstitution) : Prop := ∀ n e, σ.find? n = some e → τ.find? n = some e

theorem Extends.refl (σ : BooleanSubstitution) : σ.Extends σ := fun _ _ h => h

theorem Extends.trans {σ τ υ : BooleanSubstitution} (h₁ : σ.Extends τ) (h₂ : τ.Extends υ) : σ.Extends υ :=
  fun n e h => h₂ n e (h₁ n e h)

end BooleanSubstitution

theorem extends_and_subst_eq_of_matchAux : ∀ (p e : BooleanExpression) (σ σ' : BooleanSubstitution), matchAux p e σ = some σ' →
    σ.Extends σ' ∧ ∀ τ : BooleanSubstitution, σ'.Extends τ → p.subst τ = e
  | .var n, e, σ, σ', h => by
    unfold matchAux at h
    split at h
    · rename_i e' hf
      split at h
      · rename_i heq
        cases h
        refine ⟨BooleanSubstitution.Extends.refl _, fun τ hτ => ?_⟩
        simp [BooleanExpression.subst, BooleanSubstitution.apply, hτ n e' hf, heq]
      · cases h
    · rename_i hf
      cases h
      refine ⟨fun k x hk => ?_, fun τ hτ => ?_⟩
      · simp only [BooleanSubstitution.find?]
        split
        · rename_i hnk
          subst hnk
          rw [hf] at hk
          cases hk
        · exact hk
      · have : BooleanSubstitution.find? ((n, e) :: σ) n = some e := by simp [BooleanSubstitution.find?]
        simp [BooleanExpression.subst, BooleanSubstitution.apply, hτ n e this]
  | .tt, e, σ, σ', h => by
    cases e <;> simp only [matchAux, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact ⟨BooleanSubstitution.Extends.refl _, fun _ _ => rfl⟩
  | .ff, e, σ, σ', h => by
    cases e <;> simp only [matchAux, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact ⟨BooleanSubstitution.Extends.refl _, fun _ _ => rfl⟩
  | .not a, e, σ, σ', h => by
    cases e <;> simp only [matchAux, reduceCtorEq] at h
    rename_i a'
    obtain ⟨hext, hsub⟩ := extends_and_subst_eq_of_matchAux a a' σ σ' h
    exact ⟨hext, fun τ hτ => by simp [BooleanExpression.subst, hsub τ hτ]⟩
  | .bin o a b, e, σ, σ', h => by
    cases e <;> simp only [matchAux, reduceCtorEq] at h
    rename_i o' a' b'
    split at h
    · rename_i ho
      split at h
      · rename_i σ₁ h₁
        obtain ⟨hext₁, hsub₁⟩ := extends_and_subst_eq_of_matchAux a a' σ σ₁ h₁
        obtain ⟨hext₂, hsub₂⟩ := extends_and_subst_eq_of_matchAux b b' σ₁ σ' h
        refine ⟨hext₁.trans hext₂, fun τ hτ => ?_⟩
        simp [BooleanExpression.subst, hsub₁ τ (hext₂.trans hτ), hsub₂ τ hτ, ho]
      · cases h
    · cases h
  | .all x b, e, σ, σ', h => by
    cases e <;> simp only [matchAux, reduceCtorEq] at h
    rename_i y b'
    split at h
    · rename_i e' hf
      split at h
      · rename_i he
        subst he
        obtain ⟨hext, hsub⟩ := extends_and_subst_eq_of_matchAux b b' σ σ' h
        refine ⟨hext, fun τ hτ => ?_⟩
        have hx : τ.find? x = some (.var y) := hτ x _ (hext x _ hf)
        simp [BooleanExpression.subst, BooleanSubstitution.boundVariableName, hx, hsub τ hτ]
      · cases h
    · rename_i hf
      obtain ⟨hext, hsub⟩ := extends_and_subst_eq_of_matchAux b b' _ σ' h
      refine ⟨fun k v hk => hext k v ?_, fun τ hτ => ?_⟩
      · simp only [BooleanSubstitution.find?]
        split
        · rename_i hk'
          subst hk'
          rw [hf] at hk
          cases hk
        · exact hk
      · have h0 : BooleanSubstitution.find? ((x, .var y) :: σ) x = some (.var y) := by simp [BooleanSubstitution.find?]
        have hx : τ.find? x = some (.var y) := hτ x _ (hext x _ h0)
        simp [BooleanExpression.subst, BooleanSubstitution.boundVariableName, hx, hsub τ hτ]
  | .ex x b, e, σ, σ', h => by
    cases e <;> simp only [matchAux, reduceCtorEq] at h
    rename_i y b'
    split at h
    · rename_i e' hf
      split at h
      · rename_i he
        subst he
        obtain ⟨hext, hsub⟩ := extends_and_subst_eq_of_matchAux b b' σ σ' h
        refine ⟨hext, fun τ hτ => ?_⟩
        have hx : τ.find? x = some (.var y) := hτ x _ (hext x _ hf)
        simp [BooleanExpression.subst, BooleanSubstitution.boundVariableName, hx, hsub τ hτ]
      · cases h
    · rename_i hf
      obtain ⟨hext, hsub⟩ := extends_and_subst_eq_of_matchAux b b' _ σ' h
      refine ⟨fun k v hk => hext k v ?_, fun τ hτ => ?_⟩
      · simp only [BooleanSubstitution.find?]
        split
        · rename_i hk'
          subst hk'
          rw [hf] at hk
          cases hk
        · exact hk
      · have h0 : BooleanSubstitution.find? ((x, .var y) :: σ) x = some (.var y) := by simp [BooleanSubstitution.find?]
        have hx : τ.find? x = some (.var y) := hτ x _ (hext x _ h0)
        simp [BooleanExpression.subst, BooleanSubstitution.boundVariableName, hx, hsub τ hτ]

theorem subst_eq_of_matchExpr {p e : BooleanExpression} {σ : BooleanSubstitution} (h : matchExpr p e = some σ) :
    p.subst σ = e :=
  (extends_and_subst_eq_of_matchAux p e [] σ h).2 σ (BooleanSubstitution.Extends.refl σ)

/-- **Substitution lemma.**  Instantiating a pattern means interpreting each
metavariable by its image (a function of the assignment, so occurrences
under a binder see the bound value) and renaming the bound variables. -/
theorem eval_subst_eq_evalWithMetavariables (σ : BooleanSubstitution) :
    ∀ (e : BooleanExpression) (ρ : String → Bool),
      (e.subst σ).eval ρ = (e.renameBoundVariables σ.boundVariableName).evalWithMetavariables (fun n ρ' => (σ.apply n).eval ρ') ρ
  | .var n, ρ => rfl
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .not a, ρ => by
    have := eval_subst_eq_evalWithMetavariables σ a ρ
    simp only [BooleanExpression.eval, BooleanExpression.subst, BooleanExpression.renameBoundVariables, BooleanExpression.evalWithMetavariables] at this ⊢
    rw [this]
  | .bin o a b, ρ => by
    have ha := eval_subst_eq_evalWithMetavariables σ a ρ
    have hb := eval_subst_eq_evalWithMetavariables σ b ρ
    simp only [BooleanExpression.eval, BooleanExpression.subst, BooleanExpression.renameBoundVariables, BooleanExpression.evalWithMetavariables] at ha hb ⊢
    rw [ha, hb]
  | .all x b, ρ => by
    have hb := fun v => eval_subst_eq_evalWithMetavariables σ b (updateAssignment ρ (σ.boundVariableName x) v)
    simp only [BooleanExpression.eval, BooleanExpression.subst, BooleanExpression.renameBoundVariables, BooleanExpression.evalWithMetavariables] at hb ⊢
    simp only [hb]
  | .ex x b, ρ => by
    have hb := fun v => eval_subst_eq_evalWithMetavariables σ b (updateAssignment ρ (σ.boundVariableName x) v)
    simp only [BooleanExpression.eval, BooleanExpression.subst, BooleanExpression.renameBoundVariables, BooleanExpression.evalWithMetavariables] at hb ⊢
    simp only [hb]

/-! ## Reference rewriter -/

/-! ## Soundness -/

def RulesHold (rules : List BooleanRule) : Prop := ∀ r ∈ rules, r.Holds

/-- Two formulas have the same truth value under every assignment. -/
def Equiv (a b : BooleanExpression) : Prop := ∀ ρ, a.eval ρ = b.eval ρ

theorem rootRewrite_sound : ∀ (rules : List BooleanRule) (e : BooleanExpression)
    (s : String × BooleanExpression), RulesHold rules → rootRewrite rules e = some s → Equiv s.2 e
  | [], _, _, _, h => by simp [rootRewrite] at h
  | r :: rs, e, s, hr, h => by
    have hrs : RulesHold rs := fun r' h' => hr r' (List.mem_cons_of_mem _ h')
    unfold rootRewrite at h
    split at h
    · rename_i σ hm
      split at h
      · rename_i hind
        simp only [Option.some.injEq] at h
        subst h
        intro ρ
        rw [← subst_eq_of_matchExpr hm, eval_subst_eq_evalWithMetavariables, eval_subst_eq_evalWithMetavariables]
        refine (hr r List.mem_cons_self _ _ _ fun q hq ρ' v => ?_).symm
        simp only [matchRespectsIndependence, List.all_eq_true, decide_eq_true_eq] at hind
        exact eval_updateAssignment_of_not_free _ v _ ρ' (hind q hq)
      · exact rootRewrite_sound rs e s hrs h
    · exact rootRewrite_sound rs e s hrs h

theorem rewriteStep_sound (rules : List BooleanRule) (hr : RulesHold rules) :
    ∀ (e : BooleanExpression) (s : String × BooleanExpression), rewriteStep rules e = some s → Equiv s.2 e
  | .var n, s, h => rootRewrite_sound rules _ s hr (by simpa [rewriteStep] using h)
  | .tt, s, h => rootRewrite_sound rules _ s hr (by simpa [rewriteStep] using h)
  | .ff, s, h => rootRewrite_sound rules _ s hr (by simpa [rewriteStep] using h)
  | .not a, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact rootRewrite_sound rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        intro ρ
        have := rewriteStep_sound rules hr a s' hs ρ
        simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables] at this ⊢
        rw [this]
      · cases h
  | .bin o a b, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact rootRewrite_sound rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        intro ρ
        have := rewriteStep_sound rules hr a s' hs ρ
        simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables] at this ⊢
        rw [this]
      · split at h
        · rename_i s' hs
          simp only [Option.some.injEq] at h
          subst h
          intro ρ
          have := rewriteStep_sound rules hr b s' hs ρ
          simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables] at this ⊢
          rw [this]
        · cases h
  | .all x b, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact rootRewrite_sound rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        intro ρ
        have := fun v => rewriteStep_sound rules hr b s' hs (updateAssignment ρ x v)
        simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables] at this ⊢
        simp only [this]
      · cases h
  | .ex x b, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact rootRewrite_sound rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        intro ρ
        have := fun v => rewriteStep_sound rules hr b s' hs (updateAssignment ρ x v)
        simp only [BooleanExpression.eval, BooleanExpression.evalWithMetavariables] at this ⊢
        simp only [this]
      · cases h

/-- **Engine soundness.**  Normalizing with proved rules preserves the truth
value under every assignment, whatever the step budget. -/
theorem normalize_sound (rules : List BooleanRule) (hr : RulesHold rules) (ρ : String → Bool) :
    ∀ (fuel : Nat) (e : BooleanExpression), (normalize rules fuel e).result.eval ρ = e.eval ρ
  | 0, e => by simp [normalize]
  | fuel + 1, e => by
    simp only [normalize]
    split
    · rfl
    · rename_i id e' hs
      rw [normalize_sound rules hr ρ fuel e']
      exact rewriteStep_sound rules hr e (id, e') hs ρ

/-! ## Termination -/

/-- A weight for formulas, built from weights of negation, conjunction and
disjunction.  Each derived connective weighs one more than its elimination
into those three, so eliminating it always decreases the weight.  The fields
are the inequalities the common rules need. -/
structure BasicWeight where
  nt : Nat → Nat
  conj : Nat → Nat → Nat
  disj : Nat → Nat → Nat
  nt_mono : ∀ a a', a < a' → nt a < nt a'
  conj_monol : ∀ a a' b, a < a' → conj a b < conj a' b
  conj_monor : ∀ a b b', b < b' → conj a b < conj a b'
  disj_monol : ∀ a a' b, a < a' → disj a b < disj a' b
  disj_monor : ∀ a b b', b < b' → disj a b < disj a b'
  nt_gt : ∀ a, a < nt a
  conj_gtl : ∀ a b, a < conj a b
  conj_gtr : ∀ a b, b < conj a b
  disj_gtl : ∀ a b, a < disj a b
  disj_gtr : ∀ a b, b < disj a b
  deMorgan_conj : ∀ a b, disj (nt a) (nt b) < nt (conj a b)
  deMorgan_disj : ∀ a b, conj (nt a) (nt b) < nt (disj a b)

namespace BasicWeight

variable (W : BasicWeight)

/-- Weight of a connective applied to argument weights. -/
def weighBinary : BooleanOperator → Nat → Nat → Nat
  | .and, a, b => W.conj a b
  | .or, a, b => W.disj a b
  | .implies, a, b => W.disj (W.nt a) b + 1
  | .equivalent, a, b => W.conj (W.disj (W.nt a) b) (W.disj (W.nt b) a) + 1
  | .nand, a, b => W.nt (W.conj a b) + 1
  | .nor, a, b => W.nt (W.disj a b) + 1
  | .xor, a, b => W.disj (W.conj a (W.nt b)) (W.conj (W.nt a) b) + 1
  | .xnor, a, b => W.conj (W.disj (W.nt a) b) (W.disj (W.nt b) a) + 1

theorem weighBinary_lt_weighBinary_left (o : BooleanOperator) (a a' b : Nat) (h : a < a') : W.weighBinary o a b < W.weighBinary o a' b := by
  have hn := W.nt_mono a a' h
  cases o <;> simp only [weighBinary]
  · exact W.conj_monol _ _ _ h
  · exact W.disj_monol _ _ _ h
  · have := W.disj_monol _ _ b hn; omega
  · have h1 := W.disj_monol _ _ b hn
    have h2 := W.disj_monor (W.nt b) _ _ h
    have := W.conj_monol _ _ (W.disj (W.nt b) a) h1
    have := W.conj_monor (W.disj (W.nt a') b) _ _ h2
    omega
  · have := W.nt_mono _ _ (W.conj_monol _ _ b h); omega
  · have := W.nt_mono _ _ (W.disj_monol _ _ b h); omega
  · have h1 := W.conj_monol _ _ (W.nt b) h
    have h2 := W.conj_monol _ _ b hn
    have := W.disj_monol _ _ (W.conj (W.nt a) b) h1
    have := W.disj_monor (W.conj a' (W.nt b)) _ _ h2
    omega
  · have h1 := W.disj_monol _ _ b hn
    have h2 := W.disj_monor (W.nt b) _ _ h
    have := W.conj_monol _ _ (W.disj (W.nt b) a) h1
    have := W.conj_monor (W.disj (W.nt a') b) _ _ h2
    omega

theorem weighBinary_lt_weighBinary_right (o : BooleanOperator) (a b b' : Nat) (h : b < b') : W.weighBinary o a b < W.weighBinary o a b' := by
  have hn := W.nt_mono b b' h
  cases o <;> simp only [weighBinary]
  · exact W.conj_monor _ _ _ h
  · exact W.disj_monor _ _ _ h
  · have := W.disj_monor (W.nt a) _ _ h; omega
  · have h1 := W.disj_monor (W.nt a) _ _ h
    have h2 := W.disj_monol _ _ a hn
    have := W.conj_monol _ _ (W.disj (W.nt b) a) h1
    have := W.conj_monor (W.disj (W.nt a) b') _ _ h2
    omega
  · have := W.nt_mono _ _ (W.conj_monor a _ _ h); omega
  · have := W.nt_mono _ _ (W.disj_monor a _ _ h); omega
  · have h1 := W.conj_monor a _ _ hn
    have h2 := W.conj_monor (W.nt a) _ _ h
    have := W.disj_monol _ _ (W.conj (W.nt a) b) h1
    have := W.disj_monor (W.conj a (W.nt b')) _ _ h2
    omega
  · have h1 := W.disj_monor (W.nt a) _ _ h
    have h2 := W.disj_monol _ _ a hn
    have := W.conj_monol _ _ (W.disj (W.nt b) a) h1
    have := W.conj_monor (W.disj (W.nt a) b') _ _ h2
    omega

/-- The weight of a formula, given weights of its variables. -/
def weigh (W : BasicWeight) (env : String → Nat) : BooleanExpression → Nat
  | .var n => env n
  | .tt | .ff => 1
  | .not a => W.nt (W.weigh env a)
  | .bin o a b => W.weighBinary o (W.weigh env a) (W.weigh env b)
  | .all _ b | .ex _ b => 2 * W.weigh env b + 6

def Decreases (r : BooleanRule) : Prop := ∀ env, W.weigh env r.rhs < W.weigh env r.lhs

theorem weigh_substitution (env : String → Nat) (σ : BooleanSubstitution) :
    ∀ e : BooleanExpression, W.weigh env (e.subst σ) = W.weigh (fun n => W.weigh env (σ.apply n)) e
  | .var n => by simp [BooleanExpression.subst, weigh]
  | .tt => rfl
  | .ff => rfl
  | .not a => by simp [BooleanExpression.subst, weigh, weigh_substitution env σ a]
  | .bin o a b => by simp [BooleanExpression.subst, weigh, weigh_substitution env σ a, weigh_substitution env σ b]
  | .all x b => by simp [BooleanExpression.subst, weigh, weigh_substitution env σ b]
  | .ex x b => by simp [BooleanExpression.subst, weigh, weigh_substitution env σ b]

theorem weigh_lt_of_rootRewrite (env : String → Nat) : ∀ (rules : List BooleanRule) (e : BooleanExpression)
    (s : String × BooleanExpression), (∀ r ∈ rules, W.Decreases r) → rootRewrite rules e = some s →
      W.weigh env s.2 < W.weigh env e
  | [], _, _, _, h => by simp [rootRewrite] at h
  | r :: rs, e, s, hr, h => by
    have hrs : ∀ r' ∈ rs, W.Decreases r' := fun r' h' => hr r' (List.mem_cons_of_mem _ h')
    unfold rootRewrite at h
    split at h
    · rename_i σ hm
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rw [← subst_eq_of_matchExpr hm, W.weigh_substitution, W.weigh_substitution]
        exact hr r List.mem_cons_self _
      · exact weigh_lt_of_rootRewrite env rs e s hrs h
    · exact weigh_lt_of_rootRewrite env rs e s hrs h

theorem weigh_lt_of_rewriteStep (env : String → Nat) (rules : List BooleanRule)
    (hr : ∀ r ∈ rules, W.Decreases r) :
    ∀ (e : BooleanExpression) (s : String × BooleanExpression), rewriteStep rules e = some s →
      W.weigh env s.2 < W.weigh env e
  | .var n, s, h => W.weigh_lt_of_rootRewrite env rules _ s hr (by simpa [rewriteStep] using h)
  | .tt, s, h => W.weigh_lt_of_rootRewrite env rules _ s hr (by simpa [rewriteStep] using h)
  | .ff, s, h => W.weigh_lt_of_rootRewrite env rules _ s hr (by simpa [rewriteStep] using h)
  | .not a, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact W.weigh_lt_of_rootRewrite env rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        exact W.nt_mono _ _ (weigh_lt_of_rewriteStep env rules hr a s' hs)
      · cases h
  | .bin o a b, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact W.weigh_lt_of_rootRewrite env rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        exact W.weighBinary_lt_weighBinary_left o _ _ _ (weigh_lt_of_rewriteStep env rules hr a s' hs)
      · split at h
        · rename_i s' hs
          simp only [Option.some.injEq] at h
          subst h
          exact W.weighBinary_lt_weighBinary_right o _ _ _ (weigh_lt_of_rewriteStep env rules hr b s' hs)
        · cases h
  | .all x b, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact W.weigh_lt_of_rootRewrite env rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        have := weigh_lt_of_rewriteStep env rules hr b s' hs
        simp only [weigh]; omega
      · cases h
  | .ex x b, s, h => by
    simp only [rewriteStep] at h
    split at h
    · rename_i s' hroot
      simp only [Option.some.injEq] at h
      subst h
      exact W.weigh_lt_of_rootRewrite env rules _ s' hr hroot
    · split at h
      · rename_i s' hs
        simp only [Option.some.injEq] at h
        subst h
        have := weigh_lt_of_rewriteStep env rules hr b s' hs
        simp only [weigh]; omega
      · cases h

theorem normalize_normal_of_weigh_le (env : String → Nat) (rules : List BooleanRule)
    (hr : ∀ r ∈ rules, W.Decreases r) :
    ∀ (fuel : Nat) (e : BooleanExpression), W.weigh env e ≤ fuel → (normalize rules fuel e).normal = true
  | 0, e, he => by
    simp only [normalize, Option.isNone_iff_eq_none]
    cases hs : rewriteStep rules e with
    | none => rfl
    | some s => have := W.weigh_lt_of_rewriteStep env rules hr e s hs; omega
  | fuel + 1, e, he => by
    simp only [normalize]
    split
    · rfl
    · rename_i id e' hs
      have := W.weigh_lt_of_rewriteStep env rules hr e (id, e') hs
      exact normalize_normal_of_weigh_le env rules hr fuel e' (by simp at this; omega)

end BasicWeight

/-- Normalizing any formula with `rules` reaches a normal form within its
`W`-weight (variables weigh `0`). -/
def Terminates (rules : List BooleanRule) (W : BasicWeight) : Prop :=
  ∀ e, (normalize rules (W.weigh (fun _ => 0) e) e).normal = true

theorem BasicWeight.terminates_of_decreases (W : BasicWeight) (rules : List BooleanRule)
    (hr : ∀ r ∈ rules, W.Decreases r) : Terminates rules W :=
  fun e => W.normalize_normal_of_weigh_le _ rules hr _ e le_rfl

end OSR.Logic
