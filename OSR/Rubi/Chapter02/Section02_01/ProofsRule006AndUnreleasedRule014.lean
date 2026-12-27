module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRules002To015
public import OSR.Rubi.Chapter02.Section02_01.StatedUnreleasedRule014AndVersion4_16Rule011
public import OSR.Rubi.Chapter02.Section02_01.StatedUnreleasedRule014
public import OSR.Toolkit.ExponentialRules
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: a square root as substitution, and a power of a power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F' : Expr}

/-- RUBI 2.1 #5 -/
theorem rubi02_01Rule006ExpOverSqrtLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_01Rule006ExpOverSqrtLinearSubstitution.conditions rubi02_01Rule006ExpOverSqrtLinearSubstitution.body rubi02_01Rule006ExpOverSqrtLinearSubstitution.result rubi02_01Rule006ExpOverSqrtLinearSubstitution.integrals rubi02_01Rule006ExpOverSqrtLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  simp [rubi02_01Rule006ExpOverSqrtLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  have hR : ∀ v, I.rootDefined (c + d * v) 2 → (¬I.root (c + d * v) 2 = 0 ∨
      P.powDefined (I.root (c + d * v) 2) (-1)) → I.root (c + d * v) 2 ≠ 0 ∧ c + d * v ≠ 0 ∧
        g * (e + -(c * f * d⁻¹)) + f * g * I.root (c + d * v) 2 ^ 2 * d⁻¹ = g * (e + f * v) :=
      fun v h1 h2 => by
    have h3 : I.root (c + d * v) 2 ≠ 0 := h2.elim id (K.ne_zero _ _)
    have h4 := Q.sq _ h1
    refine ⟨h3, h4 ▸ pow_ne_zero 2 h3, ?_⟩
    rw [h4]
    field_simp
    ring
  have h0 := hF.self_of_nhds
  obtain ⟨h1, -, h2⟩ := hR t h0.2.1 h0.2.2
  have hd2 : d * 2⁻¹ * (I.root (c + d * t) 2)⁻¹ ≠ 0 := by simp [hcs, h1]
  refine ⟨fun _ => 2 * d⁻¹, _, _, hasStrictDerivAt_root_of_eventually_defined Q (hF.mono fun v h => ⟨h.2.1, (hR v h.2.1 h.2.2).2.1⟩)
    (hasStrictDerivAt_affine c d t) hcs, hd2, hasDerivAt_const _ _, ?_, hF.mono fun v h => ?_⟩
  · rw [h2]
    field_simp
  · simp [hcs, h.2.1, (hR v h.2.1 h.2.2).2.2, h.1]

theorem rubi02_01Rule006ExpOverSqrtLinearSubstitution_holds_real : rubi02_01Rule006ExpOverSqrtLinearSubstitution.HoldsForAllExponents .real := rubi02_01Rule006ExpOverSqrtLinearSubstitution_holds_of_laws PowerDerivativeLaws.real (SquareRootLaws.real .none)

theorem rubi02_01Rule006ExpOverSqrtLinearSubstitution_holds_complex : rubi02_01Rule006ExpOverSqrtLinearSubstitution.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_01Rule006ExpOverSqrtLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex (SquareRootLaws.complex .none)

/-- RUBI 2.1 #14, where the power of `d + e x` in the result has a value. -/
theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {cs : List Condition}
    (O : IsRestrictionOffBranchCuts I P rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.body F' [])
    (hU : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ v, DefinedWithPowers I P (Function.update env "x" v) F' →
      P.powDefined (env "d" + env "e" * v) (env "k" * env "m")) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.result rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  replace hU := hF.mono (hU env hcs)
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
  have h0 := hF.self_of_nhds
  have hR := hU.self_of_nhds
  refine ⟨_, hasDerivAt_pow_pow_div_pow_mul_zero K A h0.1.1 h0.1.2 hR, ?_, ?_⟩
  · have := A.ne_zero _ _ hR
    generalize P.pow (env "d" + env "e" * t) (env "k" * env "m") = R at *
    field_simp
  · filter_upwards [hF, hU] with v h h1
    have h2 := A.ne_zero _ _ h1
    simp [h, h1, h2]

theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingNondegenerate_holds_real :
    rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingNondegenerate.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingNondegenerate.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingNondegenerate.heads], fun E _ =>
    rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (.real E (by simp)) fun env hcs v h => by
      have K := PowerDerivativeLaws.realWithHeads E
      simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingNondegenerate, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, K.pow_neg_one] at hcs
      simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingNondegenerate, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, DefinedWithPowers, evalWithPowers] at h
      exact pos_or_ne_zero_of_pow_pow_defined_real h.1.1 h.1.2 hcs.2.2.2⟩

theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_complex : rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), by
    have O := IsRestrictionOffBranchCuts.complex E rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.body rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.offCutComplex
    refine rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      ⟨O.val, fun env h => ⟨(O.dom env h).1, by simp⟩⟩ fun env _ v h => ?_
    have := (O.dom _ h).2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting])
    simpa [evalWithPowers] using (this.1.2 _).1⟩⟩

end OSR.Rubi
