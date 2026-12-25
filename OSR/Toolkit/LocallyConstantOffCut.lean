module

public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-!
# Locally constant factors off a branch cut

`holdsForAllExponentsWithHeads_off_cut_of_powerOfProductSplits` proves a rule over ℂ in which `u ^ m` becomes `v ^ m` for a base `u = c v`, and the
branch cut of `v` is left out (`CalculusRule.offCutComplex`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Sums, products, and powers with constant exponents of `x` and constants: they are continuous
where they are defined. -/
def isAlgebraicTerm : Expr → Bool
  | .var _ => true
  | .int _ => true
  | .app2 .add a b => isAlgebraicTerm a && isAlgebraicTerm b
  | .app2 .mul a b => isAlgebraicTerm a && isAlgebraicTerm b
  | .pow a (.int _) => isAlgebraicTerm a
  | .pow a e => isAlgebraicTerm a && containsNoIntegral ["x"] e && !e.closed
  | _ => false

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem InterpretationLaws.continuousAt_exprValue_of_isAlgebraicTerm (L : InterpretationLaws I P) (env : String → 𝕜) (x : 𝕜) (e : Expr)
    (h : isAlgebraicTerm e = true) (hd : TermIsDefined I P (Function.update env "x" x) e) :
    ContinuousAt (fun y => exprValue I P (Function.update env "x" y) e) x := by
  induction e using isAlgebraicTerm.induct with
  | case1 n =>
    by_cases hn : n = "x"
    · subst hn
      simp only [exprValue, Function.update_self]
      exact continuousAt_id
    · simpa [exprValue, hn] using continuousAt_const
  | case2 z => simpa [exprValue] using continuousAt_const
  | case3 a b iha ihb =>
    simp only [isAlgebraicTerm, Bool.and_eq_true] at h
    exact (iha h.1 hd.1).add (ihb h.2 hd.2)
  | case4 a b iha ihb =>
    simp only [isAlgebraicTerm, Bool.and_eq_true] at h
    exact (iha h.1 hd.1).mul (ihb h.2 hd.2)
  | case5 a z iha =>
    exact (iha h hd.1).zpow₀ z (by by_cases h0 : z < 0; exacts [.inl (hd.2 h0), .inr (by omega)])
  | case6 a e h0 iha =>
    simp only [isAlgebraicTerm, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hp := fun y => termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (I := I) (P := P) (ρ := Function.update env "x" y) (a := a) h3
    obtain ⟨d1, d2, d3⟩ := (hp x).1.1 hd
    simp only [(hp _).2, (L.exprValue_update_of_not_occurs _ h2).1] at d3 ⊢
    exact ContinuousAt.comp (f := fun y => exprValue I P (Function.update env "x" y) a)
      (L.pow.deriv _ _ d3).continuousAt (iha h1 d1)
  | case7 e => simp [isAlgebraicTerm] at h
end

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem PowerOfProductSplitLaws.term_continuousIn (S : PowerOfProductSplitLaws P) (L : InterpretationLaws I P) {v : Expr}
    (h : isAlgebraicTerm v = true) : ContinuousIn S v :=
  fun _ env x hd => L.continuousAt_exprValue_of_isAlgebraicTerm env x v h hd.self_of_nhds

theorem equalValuesAwayFromCut_monomial (Mo : MonomialLaws I P) (L : InterpretationLaws I P)
    (hl : ∀ c m : 𝕜, I.lnDefined c → P.powDefined c m) (F v : Expr) :
    EqualValuesAwayFromCut P (.ofMonomial Mo L hl) F F v := fun _ h => ⟨h, rfl, trivial⟩
end

theorem equalValuesAwayFromCut_complex (E : HeadInterpretation ℂ) (F v : Expr) :
    EqualValuesAwayFromCut _ (PowerOfProductSplitLaws.complex E) F (undefinedOnBranchCutsOf F [v]) v := fun ρ h => by
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex F [v]).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, ?_, ?_⟩
  · rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  · rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    exact (h2 v (by simp)).2

theorem InterpretationLaws.allConditionsHold_of_conditions_with_heads {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {env : String → 𝕜} : ∀ {cs : List Condition}, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs
  | [], _ => trivial
  | c :: _, h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), L.allConditionsHold_of_conditions_with_heads fun d hd => h d (by simp [hd])⟩

/-- **A rule with the branch cut of `v` left out**, for a base `u = c v` of its integrand. -/
theorem holdsForAllExponentsWithHeads_off_cut_of_powerOfProductSplits {hs : List HeadSemantics} {r : CalculusRule} (u u' v v' c m : Expr)
    (hr : (decide (r.shape = .antiderivRec) && r.excluded.isEmpty && decide (r.x = "x") &&
      decide (r.offCutComplex = [v]) && variesWithVariableUnderConditions r.conditions "x" u && containsSubterm u r.body &&
      checkNonzeroConstantWithPower r.conditions c m) = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hsp : ∀ E : HeadInterpretation ℂ, PowerOfProductSplits (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.conditions u u' v v' c)
    (h : ∀ E : HeadInterpretation ℂ, ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions (undefinedOnBranchCutsOf r.body [v]) r.result r.integrals) : CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h4]
  refine ⟨?_, ?_⟩
  · rw [h3]
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    have hcs' := L.allConditionsHold_of_conditions_with_heads hcs
    have hu := hF.mono fun _ hd => (definedWithPowers_of_containsSubterm r.body h6).1 hd
    obtain ⟨c1, c0, -⟩ := checkNonzeroConstantWithPower.ne_zero_and_int_or_lnDefined h8 L hcs'
    have hv := hu.mono fun y hy => hsp E env hcs' c1 c0 y ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hy)
    refine ⟨hv.mono fun y hy => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hy.1.2.1, ?_⟩
    obtain ⟨f', hf⟩ := (hasNonzeroDerivativeNear_of_variesWithVariableUnderConditions hcs u h5 hu).2
    refine ⟨fun y => (exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)⁻¹ * f' y, ?_⟩
    filter_upwards [hf, nhdsWithin_le_nhds (eventually_eventually_nhds.2 hv)] with y hy he
    refine ⟨(hy.1.const_mul _).congr_of_eventuallyEq (he.mono fun z hz => ?_),
      mul_ne_zero (inv_ne_zero c0) hy.2⟩
    simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, hz.2.2.2]
    field_simp
  · simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h3]
    exact h E

theorem powDefined_of_ln_defined_realWithHeads (E : HeadInterpretation ℝ) (c m : ℝ) (h : (FieldInterpretation.real.withHeadInterpretation E).lnDefined c) :
    (PowerExtension.realWithHeads E).powDefined c m := .inl h

theorem powDefined_of_lnDefined_real (c m : ℝ) (h : FieldInterpretation.real.lnDefined c) : PowerExtension.real.powDefined c m :=
  .inl h

/-- `u = e x` and `v = x`. -/
theorem powerOfProductSplits_mul_var {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {cs : List Condition}
    {e : String} (h : e ≠ "x") : PowerOfProductSplits I P cs (.app2 .mul (.var e) (.var "x"))
      (.app2 .mul (.var e) (.var "x")) (.var "x") (.var "x") (.var e) := fun env _ _ _ y _ => by
  simp [TermIsDefined, exprValue, h]

/-- `u = c v`, and other forms of `u` and `v`: by the field operations. -/
macro "split_bases" L:ident : tactic => `(tactic| (
  have := ($L).fn
  first
    | grind
    | (repeat' apply And.intro) <;> first | trivial | assumption | grind))

end OSR.Toolkit
