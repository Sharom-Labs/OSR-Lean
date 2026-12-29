module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRule041
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch

@[expose] public section
noncomputable section

/-! # Partial fractions with a possibly zero constant root

Write `r = sqrt(-d/c)`, let `W` be the square root of the other
quartic, and put `u = x²`. The original denominator is
`W * c * (1 - r*u) * (1 + r*u)`. The written result inverts
`2*c`, `W * (1 - r*u)`, and `W * (1 + r*u)` separately.

If the source is defined and `c ≠ 0`, each of those divisors is
nonzero. The partial fractions then combine by a common denominator.
Neither the algebra nor the domain argument requires `r ≠ 0`.

In particular, when `d = 0` the two terms have the same integrand and
both are multiplied by `1/(2*c)`. The nonzero divisor condition is
unchanged, but a condition excluding the zero root would lose this case.
The complex proof transports the identity from turned logarithm branches
so the constant root has its principal value. The variable root keeps
its own branch domain.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A defined constant root is enough: it may vanish, since the written
fractions only invert sums or products containing that root. -/
def rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot : CalculusRule :=
  { rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot"
    legacyId := rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.legacyId
    conditions := [.ne (.var "c") (.int 0), .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))] }

private theorem rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.conditions rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.body rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.result rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot, rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H4, _, Hr⟩ := hc
  rw [L.pow.pow_neg_one] at Hr
  obtain ⟨H7, H8⟩ := hF
  have hq_1 : c * I.root (-1 * d * c⁻¹) 2 ^ 2 = -d := by
    rw [L.root_sq _ Hr]; field_simp
  have hn1 : I.root (a + b * x ^ 4) 2 ≠ 0 := fun h => H8 (by
    linear_combination -(c * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1) * (x ^ 2 * I.root (-1 * d
        * c⁻¹) 2 + 1)) * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn2 : x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination -(c * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1))
        * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn3 : I.root (a + b * x ^ 4) 2 * (1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2) = (-1)
        * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination -(c * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1))
        * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn5 : I.root (a + b * x ^ 4) 2 * (1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2) = I.root (a + b
        * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1) by ring]
    exact mul_ne_zero (hn1) (hn4)
  refine ⟨⟨⟨⟨H7, H4, Hr⟩, hn3⟩, ⟨H7, H4, Hr⟩, hn5⟩,
      ⟨mul_ne_zero (by norm_num) (H4), mul_ne_zero (by norm_num) (H4)⟩, ?_⟩
  have hn6 : 1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn7 : 1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn8 : c + d * x ^ 4 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 4) 2 * h)
  have hn9 : c + d * x ^ 4 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 : c * I.root (-1 * d * c⁻¹) 2 ^ 2 = -d := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.root (a + b * x ^ 4) 2 = X1 at *
  generalize I.root (-1 * d * c⁻¹) 2 = X2 at *
  obtain rfl : d = -(c * X2 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X2 * x ^ 2 = D1 at *
  generalize eD2 : 1 + X2 * x ^ 2 = D2 at *
  generalize eD3 : c + (-(c * X2 ^ 2)) * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

def rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.heads : List HeadSemantics := []

theorem rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot_holds_complex : rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide)
    (by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.heads])
    (fun h => absurd rfl h) (.inl rfl) fun E _ _ h0 h1 =>
      rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)

/-- The repeated-root case is admitted at a defined source point. -/
theorem rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot_instance_complex :
    let env : String → ℂ := fun k => if k = "b" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot.body := by
  norm_num [rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionWithDefinedRoot, rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.cpow_natCast,
    Complex.cpow_neg_one, Complex.mul_re, Complex.mul_im, intValue?_eq_some_iff, ComplexFunctions.sqrt]

end OSR.Rubi
