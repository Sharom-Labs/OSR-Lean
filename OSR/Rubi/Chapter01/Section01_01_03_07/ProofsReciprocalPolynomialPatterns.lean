module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_07.ProofsReciprocalPolynomial
import OSR.Toolkit.ConditionWeakening

@[expose] public section
noncomputable section

/-!
# Definedness of the degree in reciprocal polynomial substitutions

The release pattern requires a nonzero leading coefficient of the polynomial factor.
Evaluating that coefficient first evaluates the degree. This implication follows from the
semantics of a binder argument, without making assumptions about a head interpretation.
The proof for the matching release instance can therefore reuse the broader substitution.

A case with an identically zero polynomial does not refute this implication: that case
fails the leading coefficient requirement before the substitution is applied. The separate
reciprocal cut, where present, is not a polynomial condition.

This proof keeps both the source and the substitution `y = 1/x` unchanged.
Only the selector implication is needed to transport the antiderivative theorem.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- The release selectors with the nonvanishing leading coefficient supplied by the pattern. -/
def rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted : CalculusRule :=
  { rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution with
    id := rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m:42"
    conditions := [
      .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .int (.var "n"),
      .gt (.int 0) (.var "n"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))])
        (.args [(.bind ⟨"rubi1", "Expon"⟩ "x"
          (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)] }

/-- The release pattern evaluates the leading coefficient. -/
def rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted.heads : List HeadSemantics :=
  Heads.polynomialCoefficient :: rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.heads

private theorem rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted_implies_guard {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ConditionsImply I P rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted.conditions
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.conditions := by
  intro env ha condition hcondition
  have hl := ha (.ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))])
        (.args [(.bind ⟨"rubi1", "Expon"⟩ "x"
          (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0))
    (by simp [rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted])
  simp only [rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hcondition
  rcases hcondition with rfl | rfl
  · exact ha _ (by simp [rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted])
  · -- The condition evaluates the coefficient, including its degree argument.
    exact hl.1.1.1

theorem rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted.heads
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  apply CalculusRule.HoldsOffAllCutsWithHeads.real_of_implied_conditions
    (cs := rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.conditions)
    (fun _ _ => rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted_implies_guard _ _)
  have hb : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.heads
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution .real :=
    rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution_holds_real.off_all_cuts_real
  refine ⟨by simp [rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted.heads,
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.heads,
      AllHeadsHaveMeaning, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.isPolynomial],
    fun E hE => ?_⟩
  exact hb.2 E fun k hk => hE k (List.mem_cons_of_mem _ hk)

theorem rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted.heads
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  apply CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (cs := rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.conditions)
    (fun _ _ => rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted_implies_guard _ _)
  have hb : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.heads
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution .complex :=
    holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide)
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution_holds_complex
  refine ⟨by simp [rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitutionAsPrinted.heads,
      rubi01_01_03_07Rule042PolynomialTimesBinomialPowerSubstitution.heads,
      AllHeadsHaveMeaning, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.isPolynomial],
    fun E hE => ?_⟩
  exact hb.2 E fun k hk => hE k (List.mem_cons_of_mem _ hk)

end OSR.Rubi
