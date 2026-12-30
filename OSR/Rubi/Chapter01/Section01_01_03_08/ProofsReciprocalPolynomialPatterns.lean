module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules003To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_08.ProofsReciprocalFactor
import OSR.Rubi.Chapter01.Section01_01_03_08.ProofsReciprocalPolynomial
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
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- The release selectors with the nonvanishing leading coefficient supplied by the pattern. -/
def rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted : CalculusRule :=
  { rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution with
    id := rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m:21"
    conditions := [
      .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .int (.var "n"),
      .gt (.int 0) (.var "n"),
      .int (.var "m"),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))])
        (.args [(.bind ⟨"rubi1", "Expon"⟩ "x"
          (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)] }

/-- The release pattern evaluates the leading coefficient. -/
def rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted.heads : List HeadSemantics :=
  Heads.polynomialCoefficient :: rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads

private theorem rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted_implies_guard {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ConditionsImply I P rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted.conditions
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.conditions := by
  intro env ha condition hcondition
  have hl := ha (.ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))])
        (.args [(.bind ⟨"rubi1", "Expon"⟩ "x"
          (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0))
    (by simp [rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted])
  simp only [rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hcondition
  rcases hcondition with rfl | rfl
  · exact ha _ (by simp [rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted])
  · -- The condition evaluates the coefficient, including its degree argument.
    exact hl.1.1.1

theorem rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted.heads
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  apply CalculusRule.HoldsOffAllCutsWithHeads.real_of_implied_conditions
    (cs := rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.conditions)
    (fun _ _ => rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted_implies_guard _ _)
  have hb : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution .real :=
    rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_real.off_all_cuts_real
  refine ⟨by simp [rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted.heads,
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads,
      AllHeadsHaveMeaning, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.isPolynomial],
    fun E hE => ?_⟩
  exact hb.2 E fun k hk => hE k (List.mem_cons_of_mem _ hk)

theorem rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted.heads
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  apply CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (cs := rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.conditions)
    (fun _ _ => rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted_implies_guard _ _)
  have hb : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution .complex :=
    holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide)
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_complex
  refine ⟨by simp [rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrinted.heads,
      rubi01_01_03_08Rule021XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads,
      AllHeadsHaveMeaning, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.isPolynomial],
    fun E hE => ?_⟩
  exact hb.2 E fun k hk => hE k (List.mem_cons_of_mem _ hk)

/-- The release selectors with the nonvanishing leading coefficient supplied by the pattern. -/
def rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut : CalculusRule :=
  { rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution with
    id := rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.id ++ "AsPrintedOffReciprocalCut"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m:23"
    conditions := [
      .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .int (.var "n"),
      .gt (.int 0) (.var "n"),
      .nrat (.var "m"),
      .ne (.var "c") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))])
        (.args [(.bind ⟨"rubi1", "Expon"⟩ "x"
          (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)] }

/-- The release pattern evaluates the leading coefficient. -/
def rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut.heads : List HeadSemantics :=
  Heads.polynomialCoefficient :: rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads

private theorem rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut_implies_guard {𝕜 : Type} [NontriviallyNormedField 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ConditionsImply I P rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut.conditions
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.conditions := by
  intro env ha condition hcondition
  have hl := ha (.ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))])
        (.args [(.bind ⟨"rubi1", "Expon"⟩ "x"
          (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0))
    (by simp [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut])
  simp only [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hcondition
  rcases hcondition with rfl | rfl
  · exact ha _ (by simp [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut])
  · -- The condition evaluates the coefficient, including its degree argument.
    exact hl.1.1.1

theorem rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut.heads
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  apply CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions
    (cs := rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.conditions)
    (fun _ _ => rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut_implies_guard _ _)
  have hb : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution .complex :=
    holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide)
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_complex
  refine ⟨by simp [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut.heads,
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads,
      AllHeadsHaveMeaning, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.isPolynomial],
    fun E hE => ?_⟩
  exact hb.2 E fun k hk => hE k (List.mem_cons_of_mem _ hk)

end OSR.Rubi
