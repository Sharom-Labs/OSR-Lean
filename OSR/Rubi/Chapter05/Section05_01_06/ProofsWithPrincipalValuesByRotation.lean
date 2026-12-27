module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsFresnelWithDefinedScales
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsRules009To022InClosedFormPart2
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.FractionalPower.WithExt


@[expose] public section

/-!
# Rules of section 5.1.6 with principal values, by rotating the parameters

Each theorem follows from the old theorem of the rule for rotated parameters
(`holdsForAllExponentsWithHeads_of_rotated`).  The first list has the variables of the exponents, the second the weights.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_complex :
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], -2)]), ("b", [([], -2)])]
    rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_complex :
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 2)]), ("b", [([], 2)])]
    rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedRoot_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)

theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_complex :
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], -2)]), ("b", [([], -2)])]
    rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithDefinedScale_holds_off_all_cuts (by decide) (.inl (by decide)) (.inr rfl)


/-- Only the reciprocal scale occurs under a root in the written Fresnel primitive. -/
private def reciprocalScale (r : CalculusRule) : CalculusRule :=
  { r with conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0),
      .ne (.app2 .root (.pow (.var "b") (.int (-1))) (.int 2)) (.int 0)] }

private def fresnelWeights : List (String × Weight) :=
  [("a", [([], -2)]), ("b", [([], -2)])]

private theorem fresnel_of_reciprocal_scale {r : CalculusRule} {hs : List HeadSemantics}
    (shape : r.shape = .antideriv)
    (conds : r.conditions = [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0),
      .ne (.app2 .root (.var "b") (.int 2)) (.int 0)])
    (hr : (reciprocalScale r).canUseRotatedParameters [] fresnelWeights = true)
    (hcut : (reciprocalScale r).cutsStay [] fresnelWeights = true)
    (hx : r.excluded = [.var r.x]) (h : r.HoldsOffAllCutsWithHeads hs .complex) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  have old : (reciprocalScale r).HoldsOffAllCutsWithHeads hs .complex := by
    refine ⟨h.1, fun E hE => ?_⟩
    obtain ⟨h1, h2, h3⟩ := holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)
    apply holdsOffBranchCutsWithPowers_iff.2
    let S := RadicandDerivativeLaws.complex E
    have hc (env : String → ℂ) (hcs : ∀ c ∈ (reciprocalScale r).conditions,
        ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) env c) :
        ∀ c ∈ r.conditions, ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) env c := by
      simp [reciprocalScale, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        (PowerDerivativeLaws.complexWithHeads E).pow_neg_one] at hcs
      obtain ⟨hb, hd, hroot, -⟩ := hcs
      have he := S.rootDefined_and_root_ne_zero (S.inv _ ⟨hroot.2, inv_ne_zero hb⟩)
      simpa [conds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hb, hd] using he
    refine ⟨fun hn env hcs => h1 hn env (hc env hcs), fun env hcs => h2 env (hc env hcs), ?_⟩
    simp only [CalculusRule.HoldsOnDomain, reciprocalScale, shape] at h3 ⊢
    exact fun env hcs => h3 env (hc env hcs)
  have h' := holdsForAllExponentsWithHeads_of_rotated [] fresnelWeights old hr (.inl hcut) (.inr hx)
  refine ⟨h'.1, fun E hE => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h'.2 E hE
  have hc (env : String → ℂ) (hcs : ∀ c ∈ r.conditions,
      ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex env c) :
      ∀ c ∈ (reciprocalScale r).conditions,
        ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex env c := by
    simp [conds, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      PrincipalDomain.complex] at hcs
    obtain ⟨hb, hd, -⟩ := hcs
    simp [reciprocalScale, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, evalWithPowers, PrincipalDomain.complex, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one,
      hb, hd]
    refine ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), ?_⟩
    intro hz
    have he := complex_root_sq E ((env "b")⁻¹)
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    exact inv_ne_zero hb he.symm
  refine ⟨fun hn env hcs => h1 hn env (hc env hcs), fun env hcs => h2 env (hc env hcs), ?_⟩
  simp only [CalculusRule.HoldsOnDomain, reciprocalScale, shape] at h3 ⊢
  exact fun env hcs => h3 env (hc env hcs)

theorem rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  fresnel_of_reciprocal_scale rfl rfl (by decide) (by decide) rfl rubi05_01_06Rule010SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  fresnel_of_reciprocal_scale rfl rfl (by decide) (by decide) rfl rubi05_01_06Rule011SqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  fresnel_of_reciprocal_scale rfl rfl (by decide) (by decide) rfl rubi05_01_06Rule018OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  fresnel_of_reciprocal_scale rfl rfl (by decide) (by decide) rfl rubi05_01_06Rule019OneOverSqrtOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  fresnel_of_reciprocal_scale rfl rfl (by decide) (by decide) rfl rubi05_01_06Rule021OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_complex :
    rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponentsWithHeads rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate.heads .complex :=
  fresnel_of_reciprocal_scale rfl rfl (by decide) (by decide) rfl rubi05_01_06Rule022OneOverThreeHalvesPowerOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

end OSR.Rubi
