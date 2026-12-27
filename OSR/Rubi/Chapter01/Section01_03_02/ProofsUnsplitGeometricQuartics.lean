module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Geometric quartics as an intact power of a quotient -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace GeometricQuartics
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev neg (a : Expr) := mul (.int (-1)) a
abbrev pw (a : Expr) (k : Int) := Expr.pow a (.int k)
abbrev u := Expr.fn "Px" (.args [v "x"])
abbrev monomial := Expr.pow (v "x") (v "m")
abbrev den := add (v "a") (neg (mul (v "b") (v "x")))
abbrev num := add (pw (v "a") 5) (neg (mul (pw (v "b") 5) (pw (v "x") 5)))
abbrev frac := mul (mul num (pw den (-1))) (pw (pw (v "a") 3) (-1))

private theorem values {𝕜 : Type} [Field 𝕜] {a b x : 𝕜} (ha : a ≠ 0) (hx : a + -1*b*x ≠ 0) :
    (a^5 + -1*(b^5*x^5)) * (a + -1*(b*x))⁻¹ * (a^3)⁻¹ =
    a + b*x + (b^2*a⁻¹)*x^2 + (b^3*(a^2)⁻¹)*x^3 + (b^4*(a^3)⁻¹)*x^4 := by
  have hd : a + -1*(b*x) ≠ 0 := by simpa [mul_assoc] using hx
  have hx' : a - b*x ≠ 0 := by simpa [sub_eq_add_neg, mul_assoc] using hx
  rw [show a + -1*(b*x) = a - b*x by ring]
  field_simp [ha, hx']
  ring
end GeometricQuartics
open GeometricQuartics

/-- Keep the full quotient under the original power, without an integer or sign test. -/
def rubi01_03_02Rule008UnsplitGeometricQuotient : CalculusRule :=
  { rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting with
    id := "integration.rubi01_03_02Rule008UnsplitGeometricQuotient"
    conditions := [.ne (.var "a") (.int 0),
      .eq (.var "c") (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))),
      .eq (.var "d") (.app2 .mul (.pow (.var "b") (.int 3)) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))),
      .eq (.var "e") (.app2 .mul (.pow (.var "b") (.int 4)) (.pow (.pow (.var "a") (.int 3)) (.int (-1))))]
    result := .var "I1"
    integrals := [("I1", mul u (.pow frac (v "p")))] }

noncomputable def rubi01_03_02Rule008UnsplitGeometricQuotient.heads : List HeadSemantics := []

private theorem rubi01_03_02Rule008UnsplitGeometricQuotient_excluded_points_isolated {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_03_02Rule008UnsplitGeometricQuotient.conditions rubi01_03_02Rule008UnsplitGeometricQuotient.body rubi01_03_02Rule008UnsplitGeometricQuotient.excluded := by
  refine L.excluded_point_isolated fun env hc x _ => ?_
  simp only [rubi01_03_02Rule008UnsplitGeometricQuotient, rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting] at hc ⊢
  read_rule at hc ⊢
  by_cases h : env "b" = 0
  · exact .of_forall fun y => by simpa [h] using hc.1
  · have hn : -env "b" ≠ 0 := neg_ne_zero.mpr h
    refine (eventually_ne_zero_linear (env "a") (b := -env "b") hn x).mono fun y hy => ?_
    simpa using hy

private theorem rubi01_03_02Rule008UnsplitGeometricQuotient_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule008UnsplitGeometricQuotient.conditions (undefinedAtZerosOf rubi01_03_02Rule008UnsplitGeometricQuotient.body rubi01_03_02Rule008UnsplitGeometricQuotient.excluded) rubi01_03_02Rule008UnsplitGeometricQuotient.result rubi01_03_02Rule008UnsplitGeometricQuotient.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_03_02Rule008UnsplitGeometricQuotient.excluded (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi01_03_02Rule008UnsplitGeometricQuotient, rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting, ExcludedExpressionsNonzero, assignmentWithIntegrals,
    GeometricQuartics.u, GeometricQuartics.monomial, GeometricQuartics.frac, GeometricQuartics.num, GeometricQuartics.den, GeometricQuartics.pw, GeometricQuartics.add, GeometricQuartics.mul, GeometricQuartics.neg, GeometricQuartics.v] at hc hF ⊢
  read_rule at hc hF ⊢
  have ha : env "a" ≠ 0 := by tauto
  have hC : env "c" = env "b"^2 * (env "a")⁻¹ := by tauto
  have hD : env "d" = env "b"^3 * ((env "a")^2)⁻¹ := by tauto
  have hE : env "e" = env "b"^4 * ((env "a")^3)⁻¹ := by tauto
  obtain ⟨hF, hx⟩ := hF
  have eq := values ha hx
  simp only [mul_assoc] at eq ⊢
  rw [eq]
  simp only [hC, hD, hE, mul_assoc] at hF ⊢
  have hx' : env "a" + -1*(env "b"*x) ≠ 0 := by simpa [mul_assoc] using hx
  have ha3 := pow_ne_zero 3 ha
  tauto

theorem rubi01_03_02Rule008UnsplitGeometricQuotient_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule008UnsplitGeometricQuotient.heads rubi01_03_02Rule008UnsplitGeometricQuotient .real :=
  ⟨by simp [rubi01_03_02Rule008UnsplitGeometricQuotient.heads, AllHeadsHaveMeaning], fun E _ =>
    ⟨rubi01_03_02Rule008UnsplitGeometricQuotient_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_03_02Rule008UnsplitGeometricQuotient_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_03_02Rule008UnsplitGeometricQuotient_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule008UnsplitGeometricQuotient.heads rubi01_03_02Rule008UnsplitGeometricQuotient .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_03_02Rule008UnsplitGeometricQuotient.heads, AllHeadsHaveMeaning], fun E _ =>
    ⟨rubi01_03_02Rule008UnsplitGeometricQuotient_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_03_02Rule008UnsplitGeometricQuotient_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩
/-- Keep the full quotient under the original power, without an integer or sign test. -/
def rubi01_03_02Rule009UnsplitGeometricQuotient : CalculusRule :=
  { rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting with
    id := "integration.rubi01_03_02Rule009UnsplitGeometricQuotient"
    conditions := [.ne (.var "a") (.int 0),
      .eq (.var "c") (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))),
      .eq (.var "d") (.app2 .mul (.pow (.var "b") (.int 3)) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))),
      .eq (.var "e") (.app2 .mul (.pow (.var "b") (.int 4)) (.pow (.pow (.var "a") (.int 3)) (.int (-1))))]
    result := .var "I1"
    integrals := [("I1", mul (mul monomial u) (.pow frac (v "p")))] }

noncomputable def rubi01_03_02Rule009UnsplitGeometricQuotient.heads : List HeadSemantics := []

private theorem rubi01_03_02Rule009UnsplitGeometricQuotient_excluded_points_isolated {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_03_02Rule009UnsplitGeometricQuotient.conditions rubi01_03_02Rule009UnsplitGeometricQuotient.body rubi01_03_02Rule009UnsplitGeometricQuotient.excluded := by
  refine L.excluded_point_isolated fun env hc x _ => ?_
  simp only [rubi01_03_02Rule009UnsplitGeometricQuotient, rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting] at hc ⊢
  read_rule at hc ⊢
  by_cases h : env "b" = 0
  · exact .of_forall fun y => by simpa [h] using hc.1
  · have hn : -env "b" ≠ 0 := neg_ne_zero.mpr h
    refine (eventually_ne_zero_linear (env "a") (b := -env "b") hn x).mono fun y hy => ?_
    simpa using hy

private theorem rubi01_03_02Rule009UnsplitGeometricQuotient_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule009UnsplitGeometricQuotient.conditions (undefinedAtZerosOf rubi01_03_02Rule009UnsplitGeometricQuotient.body rubi01_03_02Rule009UnsplitGeometricQuotient.excluded) rubi01_03_02Rule009UnsplitGeometricQuotient.result rubi01_03_02Rule009UnsplitGeometricQuotient.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_03_02Rule009UnsplitGeometricQuotient.excluded (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi01_03_02Rule009UnsplitGeometricQuotient, rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting, ExcludedExpressionsNonzero, assignmentWithIntegrals,
    GeometricQuartics.u, GeometricQuartics.monomial, GeometricQuartics.frac, GeometricQuartics.num, GeometricQuartics.den, GeometricQuartics.pw, GeometricQuartics.add, GeometricQuartics.mul, GeometricQuartics.neg, GeometricQuartics.v] at hc hF ⊢
  read_rule at hc hF ⊢
  have ha : env "a" ≠ 0 := by tauto
  have hC : env "c" = env "b"^2 * (env "a")⁻¹ := by tauto
  have hD : env "d" = env "b"^3 * ((env "a")^2)⁻¹ := by tauto
  have hE : env "e" = env "b"^4 * ((env "a")^3)⁻¹ := by tauto
  obtain ⟨hF, hx⟩ := hF
  have eq := values ha hx
  simp only [mul_assoc] at eq ⊢
  rw [eq]
  simp only [hC, hD, hE, mul_assoc] at hF ⊢
  have hx' : env "a" + -1*(env "b"*x) ≠ 0 := by simpa [mul_assoc] using hx
  have ha3 := pow_ne_zero 3 ha
  tauto

theorem rubi01_03_02Rule009UnsplitGeometricQuotient_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule009UnsplitGeometricQuotient.heads rubi01_03_02Rule009UnsplitGeometricQuotient .real :=
  ⟨by simp [rubi01_03_02Rule009UnsplitGeometricQuotient.heads, AllHeadsHaveMeaning], fun E _ =>
    ⟨rubi01_03_02Rule009UnsplitGeometricQuotient_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_03_02Rule009UnsplitGeometricQuotient_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_03_02Rule009UnsplitGeometricQuotient_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule009UnsplitGeometricQuotient.heads rubi01_03_02Rule009UnsplitGeometricQuotient .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_03_02Rule009UnsplitGeometricQuotient.heads, AllHeadsHaveMeaning], fun E _ =>
    ⟨rubi01_03_02Rule009UnsplitGeometricQuotient_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_03_02Rule009UnsplitGeometricQuotient_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

end OSR.Rubi
