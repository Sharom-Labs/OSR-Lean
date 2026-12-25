module

public import OSR.Toolkit.LocalSubstitution

@[expose] public section

/-!
# Substitutions off a branch cut, for rules with heads

`holdsFX_subst_cut` for a rule whose statement contains heads such as `Expon`: the proof may use their meanings.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem holdsFX_subst_cut_heads {hs : List HeadSem} {r : CRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = [])
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions r.body (e :: es))
    (h : ∀ E : Ext ℂ, (∀ h ∈ hs, ∀ m, h.complex = some m → E.Gives h.sym m) →
      AntiderivSubstHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
        r.conditions (cutAway r.body (e :: es)) r.result r.integrals r.substs) :
    CRule.HoldsFX hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h4]
  exact h E hE

end OSR.Toolkit
