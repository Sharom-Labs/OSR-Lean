module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules015To081AndUnreleasedRule094
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch

@[expose] public section
noncomputable section

/-! # Partial fractions for a quartic binomial denominator

The scalar divisor is twice the stationary root `s = sqrt(-a*c)`.
Requiring the root to have a value and `s ≠ 0` also implies `c ≠ 0`,
without an independent coefficient selector. Since `s² = -a*c`,

    (s - c*x²)*(s + c*x²) = -c*(a + c*x⁴).

The right-hand side cannot vanish at a source point. Thus the two rewritten
denominators are nonzero wherever the source denominator is nonzero.
The power of `d + e*x²` is exactly the original power in both summands;
there is no sign decision or exponent addition to justify for that weight.

The real proof requires the stationary root to be real. The complex proof
uses its stationary principal value, not a domain test for a varying
function. Once the denominators are justified, adding the fractions is
a field identity over either field.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The partial fractions need only their written root and nonzero factors. -/
def rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots : CalculusRule := { rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:70"
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int 0)] }

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :

      ReductionHoldsForAllExponents I P "x"
      rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots.conditions
      rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots.body
      rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots.result
      rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots,
    rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨Hr, Hz⟩ := hc
  have H5 : c ≠ 0 := by
    intro h
    exact pow_ne_zero 2 Hz (by simpa [h] using L.root_sq _ Hr)
  obtain ⟨H6, H7⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H5) (H7)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (Hz)
  refine ⟨⟨⟨H6, Hr, hn3⟩, H6, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := Hz
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots_holds_real :
  rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots_holds_complex :
  rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>

      rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficientsAtWrittenRoots_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
