module

public import OSR.Toolkit.BranchCutSubstitution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-!
# The substitution `y = ln(c x ^ n)`

`∫ H(ln(c x ^ n)) / x dx = 1/n (∫ H(y) dy)[y = ln(c x ^ n)]`, for every `H`: the logarithm has the
derivative `n / x` where it is defined, and this is not zero, so it maps a neighborhood of a point to
a neighborhood of its value (`eventually_ln_pow`).  Nothing is asked of `H`; its domain need not be
open.  `holdsForAllExponentsWithHeads_log_substitution_real` and `holdsForAllExponentsWithHeads_ln_complex` prove the rules of this form.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- What holds at `ln(c x ^ n)` for `x` near `t` holds near `ln(c t ^ n)`. -/
theorem eventually_ln_pow {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) {c n t : 𝕜} (hn : n ≠ 0)
    (hp : ∀ᶠ v in 𝓝 t, P.powDefined v n) (hl : ∀ᶠ v in 𝓝 t, I.lnDefined (c * P.pow v n))
    {p : 𝕜 → Prop} (h : ∀ᶠ v in 𝓝 t, p (I.ln (c * P.pow v n))) :
    ∀ᶠ u in 𝓝 (I.ln (c * P.pow t n)), p u := by
  have ht : t ≠ 0 := K.ne_zero _ _ hp.self_of_nhds
  have hs : HasStrictDerivAt (fun v => I.ln (c * P.pow v n)) (n * t⁻¹) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun v => n * v⁻¹)
      (hp.and hl |>.mono fun v hv => ln_pow_deriv K L hv.1 hv.2)
      (continuousAt_const.mul (continuousAt_inv₀ ht))
  rw [← hs.map_nhds_eq (mul_ne_zero hn (inv_ne_zero ht))]
  exact h

/-- `c x ^ n`, the argument of the logarithm. -/
abbrev cTimesXToTheN : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

/-- `H' / x`, where `H'` is `H` at `ln(c x ^ n)`: the values and the domains agree. -/
def IsLogarithmComp {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (H' H : Expr) : Prop :=
  ∀ (env : String → 𝕜) (v : 𝕜),
    (DefinedWithPowers I P (Function.update env "x" v) H' →
      (P.powDefined v (env "n") ∧ I.lnDefined (env "c" * P.pow v (env "n"))) ∧
      DefinedWithPowers I P (Function.update env "x" (I.ln (env "c" * P.pow v (env "n")))) H) ∧
    evalWithPowers I P (Function.update env "x" v) H' =
      evalWithPowers I P (Function.update env "x" (I.ln (env "c" * P.pow v (env "n")))) H

theorem substitutionHoldsForAllExponents_ln {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) {cs : List Condition} {H' H : Expr}
    (hn : .ne (.var "n") (.int 0) ∈ cs) (hH : IsLogarithmComp I P H' H) :
    SubstitutionHoldsForAllExponents I P "x" cs (.app2 .mul H' (.pow (.var "x") (.int (-1))))
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")) [("I1", H)]
      [("I1", .app1 .ln cTimesXToTheN)] := by
  intro env hcs t hF
  have hn0 : env "n" ≠ 0 := by
    have := hcs _ hn
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
  have hF' : ∀ᶠ v in 𝓝 t, (P.powDefined v (env "n") ∧ I.lnDefined (env "c" * P.pow v (env "n"))) ∧
      DefinedWithPowers I P (Function.update env "x" (I.ln (env "c" * P.pow v (env "n")))) H :=
    hF.mono fun v hv => (hH env v).1 hv.1
  have hp := hF'.mono fun _ h => h.1.1
  have hl := hF'.mono fun _ h => h.1.2
  have hs : ∀ v, substitutedValueAtWithPowers I P env [("I1", .app1 .ln cTimesXToTheN)] "x" "I1" v =
      I.ln (env "c" * P.pow v (env "n")) := fun v => by simp [substitutedValueAtWithPowers, evalWithPowers]
  have ht : t ≠ 0 := K.ne_zero _ _ hp.self_of_nhds
  simp only [List.mem_singleton, forall_eq, hs]
  refine ⟨⟨?_, eventually_ln_pow K L hn0 hp hl (hF'.mono fun _ h => h.2)⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · filter_upwards [hp, hl] with v h1 h2 g hg
    obtain rfl : Expr.app1 .ln cTimesXToTheN = g := by simpa using hg
    simp [DefinedWithPowers, evalWithPowers, h1, h2]
  · exact .of_forall fun v => by
      simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, hn0]
  · refine (((hΦ.comp t (ln_pow_deriv K L hp.self_of_nhds hl.self_of_nhds)).const_mul
      (env "n")⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · simp only [evalWithPowers, (hH env t).2, Function.update_self, Int.cast_neg, Int.cast_one, K.pow_neg_one]
      field_simp
    · simp [evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, K.pow_neg_one, hs]

/-- **A rule with the substitution `y = ln(c x ^ n)` over ℝ.** -/
theorem holdsForAllExponentsWithHeads_log_substitution_real {hs : List HeadSemantics} {r : CalculusRule} {H' H : Expr}
    (hr : r = { r with
      shape := .antiderivSubst, x := "x", excluded := [], offCutReal := []
      body := .app2 .mul H' (.pow (.var "x") (.int (-1)))
      result := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")
      integrals := [("I1", H)], substs := [("I1", .app1 .ln cTimesXToTheN)] })
    (hsup : AllHeadsHaveMeaning HeadSemantics.real hs) (hn : .ne (.var "n") (.int 0) ∈ r.conditions)
    (hH : ∀ E : HeadInterpretation ℝ, IsLogarithmComp (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) H' H) :
    r.HoldsForAllExponentsWithHeads hs .real := by
  rw [hr]
  exact ⟨hsup, fun E _ => substitutionHoldsForAllExponents_ln (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) hn (hH E)⟩

/-- **A rule with the substitution `y = ln(c x ^ n)` over ℂ**, off the branch cut of the logarithm. -/
theorem holdsForAllExponentsWithHeads_ln_complex {hs : List HeadSemantics} {r : CalculusRule} {H' H : Expr}
    (hr : r = { r with
      shape := .antiderivSubst, x := "x", excluded := [], offCutComplex := [cTimesXToTheN]
      body := .app2 .mul H' (.pow (.var "x") (.int (-1)))
      result := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")
      integrals := [("I1", H)], substs := [("I1", .app1 .ln cTimesXToTheN)] })
    (hready : satisfiesOffCutSubstitutionRequirements r = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs) (hc : .ne (.var "c") (.int 0) ∈ r.conditions)
    (hn : .ne (.var "n") (.int 0) ∈ r.conditions)
    (hw : containsSubterm cTimesXToTheN r.body = true) (hw' : containsSubterm (.pow (.var "x") (.var "n")) r.body = true)
    (hH : ∀ E : HeadInterpretation ℂ, IsLogarithmComp (complexAwayFromLogCut E) (powerAwayFromLogCut E) H' H) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_substitution hready hsup (fun E _ => ?_) fun E _ => ?_
  · have hx : r.x = "x" := by rw [hr]
    have ho : r.offCutComplex = [cTimesXToTheN] := by rw [hr]
    rw [hx, ho]
    exact branchCutsAreThin_mul_pow (by decide) (by decide) hc hn hw hw'
  · rw [hr]
    exact substitutionHoldsForAllExponents_ln (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) hn (hH E)

end OSR.Toolkit
