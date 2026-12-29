module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
public import OSR.Toolkit.MovingRootQuotient
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! A moving square-root quotient `y` has the rational inverse
`(d - f y²) / (g y² - e)`. Use that inverse and its Jacobian in the residual instead of
assuming that both slopes and the quadratic coefficient are nonzero. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the written coordinate but use its explicit inverse in the Jacobian and quadratic. -/
def rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse : CalculusRule :=
  { rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution with
    id := rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.id ++ "WithRationalInverse"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:108"
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
      (.app2 .div quotientJacobian (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") quotientInverse)) (.app2 .mul (.var "C") (.pow quotientInverse (.int 2))))))]
    conditions := [.ne quotientDeterminant (.int 0)] }

private theorem moving_108_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse.conditions
      rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse.body rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse.result rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse.integrals rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse.substs := by
  let L := O.toInterpretationLaws
  simp only [rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse, rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, quotientInverseDenominator, quotientInverse, quotientDeterminant, quotientJacobian]
  refine substitutionHoldsForAllExponents_of_local fun env hc t hF => ?_
  simp only [L.evalWithPowers_eq_exprValue_and_defined_iff, L.conditionHoldsWithPowers_iff_conditionHolds] at hc hF ⊢
  have hΔ : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := by
    have h := hc _ (List.mem_singleton_self _)
    read_rule at h
    exact h
  read_rule at hF ⊢
  simp only [div_eq_mul_inv, L.pow.pow_two, L.pow.pow_neg_one, toInt?_ofNat, toInt?_neg_one,
    Option.some.injEq, exists_eq_left', Int.reduceLT, false_implies, true_implies,
    true_or, true_and, and_true, Bool.false_and, Bool.false_eq_true, false_and, false_or] at hF ⊢

  have hx : env "d" ≠ 0 ∨ env "e" ≠ 0 := by
    by_contra! h
    exact hΔ (by simp [h.1, h.2])
  have hz : env "f" ≠ 0 ∨ env "g" ≠ 0 := by
    by_contra! h
    exact hΔ (by simp [h.1, h.2])
  have h1 := O.eventually_linear_radicand_ne_zero (hF.mono fun v hv => by tauto) hx
  have h2 := O.eventually_linear_radicand_ne_zero (hF.mono fun v hv => by tauto) hz
  have hd₁ := L.eventually_hasStrictDerivAt_root_comp h1
  have hd₂ := L.eventually_hasStrictDerivAt_root_comp h2
  have hh := (h1.and (h2.and (hd₁.and hd₂))).mono fun v ⟨h1, h2, hd₁, hd₂⟩ =>
    L.moving_root_quotient_at (t := v) hΔ h1.2.1 h2.2.1 h1.2.2 h2.2.2 hd₁.2.2 hd₂.2.2
  obtain ⟨hs, hx, D, hD, hD0, hJac⟩ := hh.self_of_nhds
  refine ⟨1, D, ?_, hD, hD0, ?_, ?_, ?_⟩
  · filter_upwards [hF, hd₂] with v hv hd₂
    tauto
  · filter_upwards [hF, hh] with v hv ⟨hs, hx, _⟩
    rw [hx]
    have hs₂ := pow_ne_zero 2 hs
    simp only [mul_assoc, and_assoc] at hv ⊢
    tauto
  · rw [hx, one_mul]
    simp only [mul_assoc] at ⊢
    generalize P.pow _ (env "n") = W
    convert (congrArg (fun r => W * (env "A" + env "B" * t + env "C" * t ^ 2)⁻¹ * r) hJac).symm using 1 <;> ring
  · intro Φ v
    simp [assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
      evalWithPowers, L.pow.pow_neg_one]

theorem rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse_holds_real :
    rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse.HoldsForAllExponents .real := moving_108_of_laws InterpretationLawsNearPoint.real

theorem rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse_holds_complex :
    rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse.HoldsForAllExponents .complex := holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| moving_108_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
