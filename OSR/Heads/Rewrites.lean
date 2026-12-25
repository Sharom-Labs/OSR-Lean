module

public import OSR.HeadSemantics

@[expose] public section

/-!
# The condition that a function can be written as another one

`osr1#rewrites[f, g]` (`Cond.pred`): near every point near which `f` is defined, `g` is defined and
has the same value.

RUBI's rules that write a part `u` of the integrand differently, such as `∫ u^m dx = ∫ (a + b x)^m
dx` for a `u` that is linear in `x`, are stated with it: `u(x)` is any function, and `g` is what
RUBI puts in its place.  The two other conditions of this kind don't fit:

* `osr1#identity` asks that both functions are defined everywhere, and `a + b x^n` with a symbolic
  `n` isn't defined at `x = 0`;
* `osr1#agree` says nothing where `g` isn't defined, and the new integral needs a value there.

`g` may be defined at more points than `f`.  If it is defined at fewer, the condition is false.  So
a rule with `g(x) = a + b x^n` and a symbolic `n` leaves out the point `x = 0` (`CalculusRule.excluded`)
and has the condition `osr1#rewrites[f(x) + 0/x, a + b x^n]`, which asks nothing of `f` at `x = 0`.
On an interval where `g` has no value, such as `x < 0` for `n = 1/2`, the condition still fails if
`f` is defined there.
-/

namespace OSR.Heads

open Filter Topology

variable {𝕜 : Type} [RCLike 𝕜]

def rewritesMeaning : HeadMeaning 𝕜 :=
  .predicate fun fs _ => match fs with
    | [f, g] => ∀ t, (∀ᶠ v in 𝓝 t, f.dom v) → ∀ᶠ v in 𝓝 t, g.dom v ∧ f.val v = g.val v
    | _ => False

/-- The symbol.  Its name is written here only; everything else refers to this definition. -/
def rewritesSymbol : OpenMathSymbol := ⟨"osr1", "rewrites"⟩

noncomputable def rewrites : HeadSemantics :=
  { sym := rewritesSymbol, real := some rewritesMeaning, complex := some rewritesMeaning }

end OSR.Heads
