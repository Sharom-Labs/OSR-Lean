module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases

@[expose] public section

/-! # Preserve power domains in exponential half-angle rewrites -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Apply the half-angle identity to the base, without splitting the power. -/
def rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle : CalculusRule := { rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting with
  id := "integration.rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:26"
  conditions := [.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)]
  result := .app2 .mul (.int 1) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
    (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.pow (.app1 .cos (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2))) (.var "n")))] }

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.conditions rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.body rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.result rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle, rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, L.pow.pow_two, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (-1 + 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hc - 2 * f * L.fn.sq
        (d * 2⁻¹ + e * x * 2⁻¹)
  exact ⟨⟨h1, e1 ▸ h2⟩, Or.inl (congrArg (fun w => P.pow w n) e1.symm)⟩

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_real : rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.HoldsForAllExponents .real := rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_complex : rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_of_laws InterpretationLaws.complex

/-- Apply the half-angle identity to the base, without splitting the power. -/
def rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle : CalculusRule := { rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting with
  id := "integration.rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:27"
  conditions := [.eq (.app2 .add (.var "f") (.var "g")) (.int 0)]
  result := .app2 .mul (.int 1) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
    (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.pow (.app1 .sin (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2))) (.var "n")))] }

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.conditions rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.body rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.result rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle, rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, L.pow.pow_two, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hc
  exact ⟨⟨h1, e1 ▸ h2⟩, Or.inl (congrArg (fun w => P.pow w n) e1.symm)⟩

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_real : rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.HoldsForAllExponents .real := rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_complex : rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewritingWithUnsplitHalfAngle_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
