module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Half-angle squares kept inside the original power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the half-angle square and its coefficient inside the original power. -/
def rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle : CalculusRule :=
  let u : Expr := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting with
    id := "integration.rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle"
    conditions := [.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)]
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "g")) (.pow (.app1 .cosh u) (.int 2))) (.var "n")))] }

private theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.conditions rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.body
      rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.result rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle, rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, L.pow.pow_neg_one, L.pow.pow_two, L.fn.cosh_def] at hc hF ⊢
  let u := env "d" + env "e" * x
  have e : u = 2 * (u * 2⁻¹) := by field_simp
  have hh := (L.fn.cosh_two_mul_and_sinh_two_mul u (u * 2⁻¹) e).1
  have hs := L.fn.hsq (u * 2⁻¹)
  have hb : env "f" + env "g" * I.fn .cosh u = 2 * env "g" * I.fn .cosh (u * 2⁻¹) ^ 2 := by
    rw [hh]
    linear_combination hc - 2 * env "g" * hs
  change _ ∧ P.powDefined (env "f" + env "g" * I.fn .cosh u) (env "n") at hF
  rw [hb] at hF
  refine ⟨by tauto, ?_⟩
  rw [show env "d" + env "e" * x = u from rfl, hb]
  exact Or.inl rfl

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_real : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.HoldsForAllExponents .real :=
  rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_of_laws .real

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_complex : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_of_laws .complex

/-- Keep the half-angle square and its coefficient inside the original power. -/
def rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle : CalculusRule :=
  let u : Expr := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting with
    id := "integration.rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle"
    conditions := [.eq (.app2 .add (.var "f") (.var "g")) (.int 0)]
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "g")) (.pow (.app1 .sinh u) (.int 2))) (.var "n")))] }

private theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.conditions rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.body
      rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.result rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle, rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, L.pow.pow_neg_one, L.pow.pow_two, L.fn.sinh_def, L.fn.cosh_def] at hc hF ⊢
  let u := env "d" + env "e" * x
  have e : u = 2 * (u * 2⁻¹) := by field_simp
  have hh := (L.fn.cosh_two_mul_and_sinh_two_mul u (u * 2⁻¹) e).1
  have hs := L.fn.hsq (u * 2⁻¹)
  have hb : env "f" + env "g" * I.fn .cosh u = 2 * env "g" * I.fn .sinh (u * 2⁻¹) ^ 2 := by
    rw [hh]
    linear_combination hc
  change _ ∧ P.powDefined (env "f" + env "g" * I.fn .cosh u) (env "n") at hF
  rw [hb] at hF
  refine ⟨by tauto, ?_⟩
  rw [show env "d" + env "e" * x = u from rfl, hb]
  exact Or.inl rfl

theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_real : rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.HoldsForAllExponents .real :=
  rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_of_laws .real

theorem rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_complex : rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule027ExpTimesPowerOfLinearInCoshRewritingWithUnsplitHalfAngle_holds_of_laws .complex

end OSR.Rubi
