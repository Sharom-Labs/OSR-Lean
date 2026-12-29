module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules017To021
public import OSR.Toolkit.MatchedPolynomialDegrees
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_03_04.ProofsPolynomialDerivative

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

def polynomialReductionOrder : Expr := .app2 .add
  (.app2 .add (writtenDegree "Pm") (.app2 .mul (writtenDegree "Qn") (.var "p"))) (.int 1)

/-- The release tests require an ordered pair of degrees and a strictly negative denominator factor. -/
def rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted : CalculusRule := { rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction with
  id := "integration.rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted"
  conditions := [polynomialTest "Pm", polynomialTest "Qn", .gt (.int (-1)) (.var "p"),
    .gt (writtenDegree "Qn") (.int 1), .gt (.app2 .add (writtenDegree "Pm") (.int 1)) (writtenDegree "Qn"),
    .gt (.int 0) polynomialReductionOrder] }

noncomputable def rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads

private theorem printed21_imply_guards {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hne : ∀ u : 𝕜, I.lt u 0 → u ≠ 0) :
    ConditionsImply I P rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.conditions rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.conditions := by
  intro env h
  have hp := h (polynomialTest "Pm") (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted])
  have hq := h (polynomialTest "Qn") (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted])
  have ho := h (.gt (.int 0) polynomialReductionOrder) (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted])
  simp only [polynomialTest, polynomialReductionOrder, writtenDegree, degreePolynomial] at hp hq ho
  read_rule at hp hq ho
  let f : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pm" [v], fun v => I.ext.fnDefined "Pm" [v]⟩
  let g : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Qn" [v], fun v => I.ext.fnDefined "Qn" [v]⟩
  have hf : IsPolynomialFunction f := (hP _ _).1 hp.2
  have hg : IsPolynomialFunction g := (hP _ _).1 hq.2
  have ef := exponent_head_eq_natDegree hX f
  have eg := exponent_head_eq_natDegree hX g
  have hlf := coefficient_head_eq_polynomial_coeff hC hf _ ef
  have hlg := coefficient_head_eq_polynomial_coeff hC hg _ eg
  have hq0 : polynomialOfFunction g.val ≠ 0 := ((hX.2 _ _).1 ho.1.2.2).2
  intro c hc
  simp only [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> read_rule
  · exact hp
  · exact hq
  · exact ⟨ho.1, hne _ ho.2⟩
  · refine ⟨⟨ho.1.2, hq.1, hlg.1⟩, ?_⟩
    change I.ext.bind polynomialCoefficient.sym [g.val] [I.ext.bind polynomialDegree.sym [g.val] []] ≠ 0
    rw [hlg.2]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  · exact ⟨ho.1.1, hp.1, hlf.1⟩

theorem rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted_holds_real : rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads .real := by
  refine CalculusRule.HoldsOffAllCutsWithHeads.real_of_implied_conditions (cs := rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.conditions) ?_ ?_
  · intro E hE
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    refine printed21_imply_guards hP hX hC ?_
    exact fun _ hu => ne_of_lt hu
  · exact rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_real

theorem rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted_holds_complex : rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions (cs := rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.conditions) ?_ ?_
  · intro E hE
    have hP := hE isPolynomial (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_04Rule021PolynomialTimesPolynomialPowerReductionAsPrinted.heads, rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction.heads]) _ rfl
    refine printed21_imply_guards hP hX hC ?_
    intro u hu h0
    subst u
    simp [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at hu
  · exact holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) rubi01_03_04Rule021PolynomialTimesPolynomialPowerReduction_holds_complex

end OSR.Rubi
