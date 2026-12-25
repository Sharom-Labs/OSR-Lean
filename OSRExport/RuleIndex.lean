import OSR.Calculus
import OSR.Core.CalculusRewrite
import OSR.Rewrite

/-!
# An index of the rules for the conformance cases

The conformance cases of the Integration set need the first rule that applies to a seed, for two seeds per
rule.  `Calculus.rewriteWithFirstMatchingRule` tries every rule; `RuleIndex.rewrite` gives the same result and tries only the rules
whose *key* fits the seed.

The matcher (`matchExprExtending`) is syntactic: a variable of the pattern takes any expression (the same one at each of
its places), and every other node only the same node.  The key of a pattern has the nodes of its first
`keyDepth` levels, `none` at and below a variable.  If a pattern matches an expression, their keys fit
(`keysFit_of_matchAux`), so no rule that applies is left out; whether a rule applies, `CalculusRule.apply?` decides.
-/

namespace OSRExport

open OSR

namespace RuleIndex

/-- The length of a key of `d` levels: a node and the keys of two children. -/
def keySize : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + (keySize d + keySize d)

/-- The key below a node without that child. -/
def missingChildKey (d : Nat) : List (Option UInt64) := List.replicate (keySize d) (some 0)

def symbolCode (s : OpenMathSymbol) : UInt64 := mixHash (hash s.cd) (hash s.name)

/-- The first `d` levels of an expression, node by node; `none` at and below a variable that is `free`. -/
def expressionKey (free : String → Bool) : Nat → Expr → List (Option UInt64)
  | 0, _ => []
  | d + 1, .var n =>
    if free n then List.replicate (keySize (d + 1)) none else some 1 :: (missingChildKey d ++ missingChildKey d)
  | d + 1, .int z => some (mixHash 2 (hash z)) :: (missingChildKey d ++ missingChildKey d)
  | d + 1, .const c => some (mixHash 3 (symbolCode c.symbol)) :: (missingChildKey d ++ missingChildKey d)
  | d + 1, .app1 o a => some (mixHash 4 (symbolCode o.symbol)) :: (expressionKey free d a ++ missingChildKey d)
  | d + 1, .app2 o a b => some (mixHash 5 (symbolCode o.symbol)) :: (expressionKey free d a ++ expressionKey free d b)
  | d + 1, .pow a b => some 6 :: (expressionKey free d a ++ expressionKey free d b)
  | d + 1, _ => some 7 :: (missingChildKey d ++ missingChildKey d)

/-- A key of a pattern fits a key of an expression: equal but for the variables. -/
def KeysFit : List (Option UInt64) → List (Option UInt64) → Prop :=
  List.Forall₂ fun p e => p = none ∨ p = e

theorem keysFit_refl (l : List (Option UInt64)) : KeysFit l l :=
  List.forall₂_same.2 fun _ _ => .inr rfl

theorem length_expressionKey (free : String → Bool) : ∀ (d : Nat) (e : Expr), (expressionKey free d e).length = keySize d
  | 0, _ => rfl
  | d + 1, e => by
    have hn : (missingChildKey d).length = keySize d := List.length_replicate
    cases e with
    | var n =>
      by_cases h : free n
      · simp [expressionKey, h]
      · simp [expressionKey, h, hn, keySize, Nat.add_comm]
    | _ => simp [expressionKey, hn, length_expressionKey free d, keySize, Nat.add_comm]

theorem keysFit_replicate_none : ∀ {n : Nat} {l : List (Option UInt64)}, l.length = n →
    KeysFit (List.replicate n none) l
  | 0, [], _ => .nil
  | n + 1, _ :: _, h => .cons (.inl rfl) (keysFit_replicate_none (by simpa using h))

theorem KeysFit.append {a b c d : List (Option UInt64)} (h : KeysFit a b) (h' : KeysFit c d) :
    KeysFit (a ++ c) (b ++ d) :=
  List.rel_append h h'

/-- If the pattern `p` matches `e`, the key of `p` fits the key of `e`.  A variable that is not `free` must
stand for a variable (the bound variable of a rule: `CalculusRule.apply?` starts with its image). -/
theorem keysFit_of_matchAux (free : String → Bool) : ∀ (d : Nat) (p e : Expr) (σ σ' : Substitution),
    (∀ n, free n = false → ∃ y, σ.find? n = some (.var y)) → matchExprExtending p e σ = some σ' →
    KeysFit (expressionKey free d p) (expressionKey (fun _ => false) d e)
  | 0, _, _, _, _, _, _ => .nil
  | d + 1, p, e, σ, σ', hσ, h => by
    have step : ∀ {q f : Expr} {τ τ' : Substitution}, (∀ n, free n = false → ∃ y, τ.find? n = some (.var y)) →
        matchExprExtending q f τ = some τ' → KeysFit (expressionKey free d q) (expressionKey (fun _ => false) d f) ∧
          ∀ n, free n = false → ∃ y, τ'.find? n = some (.var y) := by
      intro q f τ τ' hτ hm
      refine ⟨keysFit_of_matchAux free d q f τ τ' hτ hm, fun n hn => ?_⟩
      obtain ⟨y, hy⟩ := hτ n hn
      exact ⟨y, (matchExprExtending_extends_and_subst_eq q f τ τ' hm).1 n _ hy⟩
    cases p with
    | var n =>
      by_cases hn : free n
      · simp only [expressionKey, hn, ite_true]
        exact keysFit_replicate_none (length_expressionKey _ (d + 1) e)
      · obtain ⟨y, hy⟩ := hσ n (by simpa using hn)
        simp only [matchExprExtending, hy] at h
        split at h
        · rename_i he
          subst he
          simp only [expressionKey, hn, Bool.false_eq_true, ite_false]
          exact keysFit_refl _
        · cases h
    | int z =>
      cases e <;> simp only [matchExprExtending, reduceCtorEq] at h
      split at h
      · rename_i hz; subst hz; exact keysFit_refl _
      · cases h
    | const c =>
      cases e <;> simp only [matchExprExtending, reduceCtorEq] at h
      split at h
      · rename_i hc; cases hc; exact keysFit_refl _
      · cases h
    | app1 o a =>
      cases e <;> simp only [matchExprExtending, reduceCtorEq] at h
      split at h
      · rename_i ho; subst ho
        exact .cons (.inr rfl) ((step hσ h).1.append (keysFit_refl _))
      · cases h
    | app2 o a b =>
      cases e <;> simp only [matchExprExtending, reduceCtorEq] at h
      split at h
      · rename_i ho; subst ho
        split at h
        · rename_i τ hτ
          obtain ⟨h₁, h₂⟩ := step hσ hτ
          exact .cons (.inr rfl) (h₁.append (step h₂ h).1)
        · cases h
      · cases h
    | pow a b =>
      cases e <;> simp only [matchExprExtending, reduceCtorEq] at h
      split at h
      · rename_i τ hτ
        obtain ⟨h₁, h₂⟩ := step hσ hτ
        exact .cons (.inr rfl) (h₁.append (step h₂ h).1)
      · cases h
    | _ => cases e <;> simp only [matchExprExtending, reduceCtorEq] at h

/-- A tree over keys: at each node the rules that end here, and the subtree of each next entry. -/
inductive Tree where
  | node (rules : Array Nat) (next : List (Option UInt64 × Tree))
  deriving Inhabited

partial def Tree.insert (i : Nat) : List (Option UInt64) → Tree → Tree
  | [], .node rules next => .node (rules.push i) next
  | k :: ks, .node rules next =>
    if next.any (·.1 == k) then
      .node rules (next.map fun (k', t) => (k', if k' == k then t.insert i ks else t))
    else .node rules ((k, Tree.insert i ks (.node #[] [])) :: next)

/-- The rules whose key fits `ks`, added to `out`. -/
partial def Tree.lookup : List (Option UInt64) → Tree → Array Nat → Array Nat
  | [], .node rules _, out => out ++ rules
  | k :: ks, .node _ next, out => next.foldl (init := out) fun out (k', t) =>
    if k' == none || k' == k then t.lookup ks out else out

end RuleIndex

/-- Three levels tell the products and powers of the Integration rules apart. -/
def keyDepth : Nat := 3

/-- The antiderivative rules of a list by their keys, and all rules in their order. -/
structure RuleIndex where
  rules : Array Calculus.CalculusRule
  tree : RuleIndex.Tree

def RuleIndex.ofRules (rules : List Calculus.CalculusRule) : RuleIndex :=
  let rules := rules.toArray
  { rules, tree := rules.zipIdx.foldl (init := .node #[] []) fun t (r, i) =>
      if r.shape = .antideriv then t.insert i (expressionKey (· != r.x) keyDepth r.body) else t }

/-- The result of `Calculus.rewriteWithFirstMatchingRule` with the rules of the index: the first one that applies.  Only integrals
use the index. -/
def RuleIndex.rewrite (ix : RuleIndex) (t : Calculus.CalculusTerm) : Option (String × Calculus.CalculusTerm) :=
  match t with
  | .integral _ e =>
    let fits := ix.tree.lookup (expressionKey (fun _ => false) keyDepth e) #[]
    Calculus.rewriteWithFirstMatchingRule ((fits.qsort (· < ·)).toList.map (ix.rules[·]!)) t
  | _ => Calculus.rewriteWithFirstMatchingRule ix.rules.toList t

end OSRExport
