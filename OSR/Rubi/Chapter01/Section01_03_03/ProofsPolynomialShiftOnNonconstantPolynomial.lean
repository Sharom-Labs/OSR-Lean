module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules001To018
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020
public import OSR.Toolkit.MatchedPolynomialDegrees
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_03_03.ProofsPolynomialShift
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! The written lower bound on degree makes the centering shift well-defined.
In fact any positive polynomial degree suffices, whether or not the shifted
polynomial has few enough terms for Rubi to select the rule. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- The next-to-leading coefficient index as written in the centering shift. -/
def precedingDegree (f : String) : Expr :=
  .app2 .add (writtenDegree f) (.app2 .mul (.int (-1)) (.int 1))

/-- The same shift as in the integrand's written change of coordinate. -/
def centeringShift (f : String) : Expr :=
  .app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [degreePolynomial f]) (.args [precedingDegree f]))
    (.pow (.app2 .mul (writtenDegree f) (writtenLeading f)) (.int (-1)))

private theorem centering_shift_defined {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) :
    ConditionsImply I P [polynomialTest "Pn", .ne (writtenDegree "Pn") (.int 0)]
      [.defined (centeringShift "Pn")] := by
  intro env hc e he
  have hp := hc (polynomialTest "Pn") (by simp)
  have hn := hc (.ne (writtenDegree "Pn") (.int 0)) (by simp)
  simp only [List.mem_singleton] at he
  subst e
  simp only [polynomialTest, centeringShift, precedingDegree, writtenLeading, writtenDegree, degreePolynomial] at hp hn ⊢
  read_rule at hp hn ⊢
  let f : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pn" [v], fun v => I.ext.fnDefined "Pn" [v]⟩
  have hf : IsPolynomialFunction f := (hP _ _).1 hp.2
  let q := polynomialOfFunction f.val
  let n := q.natDegree
  have en : I.ext.bind polynomialDegree.sym [f.val] [] = (n : 𝕜) := exponent_head_eq_natDegree hX f
  have nz : (n : 𝕜) ≠ 0 := en ▸ hn.2
  have np : 0 < n := Nat.pos_of_ne_zero (fun h => nz (by simp [h]))
  have em : (n : 𝕜) + -1 = ((n - 1 : ℕ) : 𝕜) := by rw [Nat.cast_sub np, Nat.cast_one, sub_eq_add_neg]
  have el := coefficient_head_eq_polynomial_coeff hC hf n en
  have ep := coefficient_head_eq_polynomial_coeff hC hf
    (k := I.ext.bind polynomialDegree.sym [f.val] [] + (-1) * 1) (n - 1) (by rw [mul_one, en]; exact em)
  have qz : q ≠ 0 := ((hX.2 _ _).1 hn.1.2).2
  have lc : q.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr qz
  refine ⟨⟨hn.1, hp.1, ep.1⟩, ⟨hn.1, hn.1, hp.1, el.1⟩, Or.inl ⟨-1, toInt_neg_one I, fun _ => ?_⟩⟩
  change I.ext.bind polynomialDegree.sym [f.val] [] *
    I.ext.bind polynomialCoefficient.sym [f.val] [I.ext.bind polynomialDegree.sym [f.val] []] ≠ 0
  rw [el.2, en]
  exact mul_ne_zero nz lc

/-- The printed degree selector already implies that the centering shift has a value. -/
def rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial : CalculusRule := { rubi01_03_03Rule008PolynomialPowerSubstitution with
  id := "integration.rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m:8"
  conditions := [polynomialTest "Pn", .ne (writtenDegree "Pn") (.int 0)] }

noncomputable def rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads : List HeadSemantics := rubi01_03_03Rule008PolynomialPowerSubstitution.heads

theorem rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial_holds_real :
    rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.HoldsForAllExponentsWithHeads rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads .real := by
  apply CalculusRule.HoldsOffAllCutsWithHeads.real_of_implied_conditions (cs := rubi01_03_03Rule008PolynomialPowerSubstitution.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl
    have hg := centering_shift_defined hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_03Rule008PolynomialPowerSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      first
      | exact hg (.defined (centeringShift "Pn")) (by simp)
      | apply hc; simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial, polynomialTest, degreePolynomial]
  · exact rubi01_03_03Rule008PolynomialPowerSubstitution_holds_real

theorem rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial_holds_complex :
    rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.HoldsForAllExponentsWithHeads rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  apply CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions (cs := rubi01_03_03Rule008PolynomialPowerSubstitution.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads]) _ rfl
    have hg := centering_shift_defined hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_03Rule008PolynomialPowerSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      first
      | exact hg (.defined (centeringShift "Pn")) (by simp)
      | apply hc; simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial, polynomialTest, degreePolynomial]
  · exact holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) rubi01_03_03Rule008PolynomialPowerSubstitution_holds_complex

/-- The printed degree selector already implies that the centering shift has a value. -/
def rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial : CalculusRule := { rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution with
  id := "integration.rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m:11"
  conditions := [polynomialTest "Pn", polynomialTest "Qx", .ne (writtenDegree "Pn") (.int 0)] }

noncomputable def rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads : List HeadSemantics := rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads

theorem rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial_holds_real :
    rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.HoldsForAllExponentsWithHeads rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads .real := by
  apply CalculusRule.HoldsOffAllCutsWithHeads.real_of_implied_conditions (cs := rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl
    have hg := centering_shift_defined hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      first
      | exact hg (.defined (centeringShift "Pn")) (by simp)
      | apply hc; simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial, polynomialTest, degreePolynomial]
  · exact rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution_holds_real

theorem rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial_holds_complex :
    rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.HoldsForAllExponentsWithHeads rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  apply CalculusRule.HoldsOffAllCutsWithHeads.complex_of_implied_conditions (cs := rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.conditions) ?_ ?_
  · intro E hE env hc
    have hP := hE isPolynomial (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl
    have hX := hE polynomialDegree (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl
    have hC := hE polynomialCoefficient (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads]) _ rfl
    have hg := centering_shift_defined hP hX hC env
      (fun c hm => hc c (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial] at hm ⊢; tauto))
    intro c hm
    simp only [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      first
      | exact hg (.defined (centeringShift "Pn")) (by simp)
      | apply hc; simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial, polynomialTest, degreePolynomial]
  · exact holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution_holds_complex

end OSR.Rubi
