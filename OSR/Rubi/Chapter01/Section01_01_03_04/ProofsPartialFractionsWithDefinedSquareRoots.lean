module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRule053
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs of the rules with wider conditions -/

/-!
## Why the zero root is admissible

Let `r` be the written square root of `-a/b`, let `u = x²`, and let `s`
be the nonzero scaling function in the rule. The two fraction denominators
contain `s * (r + u)` and `s * (r - u)`, respectively. Their product is
nonzero on the source domain since `a + b x⁴ = -b * (r + u) * (r - u)`
and the source inverts this quadratic in `u`. No step divides by `r`.

When `a = 0`, the two linear factors reduce to `u` and `-u`. The source
still excludes `u = 0`, so both fractions have a value, and the difference
of the fractions gives the source with its written numerator `x²`.
Over the complex field the turned-branch argument transports the statement
to principal values without imposing a sign on the constant radicand.

The instance uses the constant scaling function `s = 1`. The proof does
not assume that scaling function is constant in its parameters: only that
its value is defined and nonzero for each fixed parameter assignment.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A defined constant root is enough: it may vanish, since the written
fractions only invert sums or products containing that root. -/
def rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot : CalculusRule :=
  { rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot"
    legacyId := rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.legacyId
    conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0), .ne (.var "b") (.int 0),
      .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))] }

private theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.conditions rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.body rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.result rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨hs, hs0⟩, hb, _, Hr⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  rw [L.pow.pow_neg_one] at Hr
  have h3 := Hr
  have h4 := L.root_sq _ h3
  generalize I.root (-1 * a * b⁻¹) 2 = r at *
  generalize I.root (c + d * x ^ 4) 2 = X at *
  generalize I.ext.fn "s" [a, b] = s at *
  have h5 : a = -b * r ^ 2 := by rw [h4]; field_simp
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : a + b * x ^ 4 = -b * ((r + x ^ 2) * (r + -1 * x ^ 2)) := by linear_combination h5
  rw [e1] at h8
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h8)
  have e2 : s * r + s * x ^ 2 = s * (r + x ^ 2) := by ring
  have e3 : s * r + -1 * s * x ^ 2 = s * (r + -1 * x ^ 2) := by ring
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [e1, e2, e3]
  refine ⟨⟨⟨⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h10) h9⟩,
    ⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h11) h9⟩, ⟨⟨hs, h2b⟩, hs, h2b⟩, ?_⟩
  generalize eA : r + x ^ 2 = A at *
  generalize eB : r + -1 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring

def rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot_holds_complex : rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.heads])
    (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 =>
      rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot_holds_of_laws (InterpretationLawsNearPoint.turned E h0 h1)

/-- The repeated-root case is admitted at a defined source point. -/
theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.body := by
  norm_num [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.cpow_natCast,
    Complex.cpow_neg_one, Complex.mul_re, Complex.mul_im, intValue?_eq_some_iff, ComplexFunctions.sqrt]

/-- Over the reals the constant root only needs to be defined, not nonzero. -/
theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot_holds_real :
    rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot.heads], fun E _ =>
    rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

end OSR.Rubi
