module

public import OSR.Core.Rule
public import OSR.Interp

@[expose] public section

/-!
# OSR rules

A `Rule` is an oriented rewrite `lhs ⟶ rhs` with explicit variables,
conditions and operational metadata.  Its mathematical content is the
proposition `Rule.Holds r d`, computed from the rule data itself:

> for every assignment satisfying the conditions, if the pattern is defined
> then the replacement is defined and has the same value.

This is the soundness property a rewriting engine needs for a forward
rewrite: rewriting never turns a meaningful expression into a different value
or into a meaningless one.  Because the statement is derived from the same
`Expr` values that the exporter serializes, the proved theorem and the exported
rule describe the same transformation (see `docs/trust-model.md` for what this
does and does not guarantee).

Rewrite *strategy* — ordering, repetition, termination — is not part of the
statement.  Profiles and priorities are metadata for engines.
-/

namespace OSR

namespace Condition

variable {α : Type} [Field α]

/-- Meaning of a condition. -/
def Holds (I : FieldInterpretation α) (env : String → α) : Condition → Prop
  | .ne a b => Defined I env a ∧ Defined I env b ∧ eval I env a ≠ eval I env b
  | .gt a b => Defined I env a ∧ Defined I env b ∧ I.lt (eval I env b) (eval I env a)
  | .eq a b => Defined I env a ∧ Defined I env b ∧ eval I env a = eval I env b
  | .int a => Defined I env a ∧ ∃ n, I.toInt? (eval I env a) = some n
  | .ge a b => Defined I env a ∧ Defined I env b ∧
      (I.lt (eval I env b) (eval I env a) ∨ eval I env a = eval I env b)
  | .or c d => c.Holds I env ∨ d.Holds I env
  | .nint a => Defined I env a ∧ ¬ ∃ n, I.toInt? (eval I env a) = some n
  | .rat a => Defined I env a ∧ ∃ q : ℚ, eval I env a = (q : α)
  | .nrat a => Defined I env a ∧ ¬ ∃ q : ℚ, eval I env a = (q : α)
  | .defined a => Defined I env a
  | .pred s x b a => DefinedArguments I env a ∧ DefinedSomewhere I env x b ∧
      I.ext.pred s (evalBodiesAsFunctions I env x b) (evalArguments I env a)

end Condition

namespace Rule

variable {α : Type} [Field α]

/-- Soundness of the forward rewrite under an interpretation. -/
def Sound (r : Rule) (I : FieldInterpretation α) : Prop :=
  ∀ env : String → α, (∀ c ∈ r.conditions, c.Holds I env) →
    Defined I env r.lhs → Defined I env r.rhs ∧ eval I env r.lhs = eval I env r.rhs

end Rule

/-- The proposition certified for a rule in a domain. -/
def Rule.Holds (r : Rule) : Domain → Prop
  | .real => r.Sound FieldInterpretation.real
  | .complex => r.Sound FieldInterpretation.complex
  -- Field expressions have no Boolean interpretation.
  | .boolean => False

end OSR
