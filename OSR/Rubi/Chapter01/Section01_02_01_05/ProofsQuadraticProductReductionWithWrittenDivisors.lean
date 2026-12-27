module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.Algebraic
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuadraticPowers

@[expose] public section

/-! # A quadratic product reduction at arbitrary powers

Both quadratic powers can be shifted wherever the integrands are defined.
The two written divisors share the same three nonzero factors.
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction with
    id := "integration.rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:17"
    conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.conditions
      rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.body
      rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.result rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors, rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hc, hp⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hDi := hD.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have dl : HasDerivAt (fun v => a * h + -(g * c * v)) (-(g * c)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (g * c)).neg.const_add (a * h)
  convert (((dl.mul (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul
    (Toolkit.hasDerivAt_pow_quadratic K hD.self_of_nhds)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (h1.const_mul (2 * (4 * a * c * (p + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_real : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_complex : rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_off_all_cuts

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction.conditions := by
  norm_num [rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors, rubi01_02_01_05Rule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]

end OSR.Rubi
