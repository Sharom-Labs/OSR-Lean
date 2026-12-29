module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules002To007
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Factor quartics without distributing their powers over the factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace UnsplitQuartics
abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sq (z : Expr) := Expr.pow z (.int 2)
abbrev inv (z : Expr) := Expr.pow z (.int (-1))
abbrev root (z : Expr) := Expr.app2 .root z (.int 2)
abbrev u := Expr.fn "Px" (.args [v "x"])
abbrev monomial := Expr.pow (v "x") (v "m")
abbrev offset := mul (v "b") (inv (v "d"))
abbrev disc (c : Expr) := add (add (sq (v "d")) (mul (mul (.int 8) offset) (sq (v "e"))))
  (mul (mul (.int (-4)) c) (v "e"))
abbrev factor (s : Int) (c : Expr) := add (add offset
  (mul (mul (add (v "d") (mul (.int s) (root (disc c)))) (inv (mul (.int 2) (v "e")))) (v "x"))) (sq (v "x"))
abbrev product (c : Expr) := mul (v "e") (mul (factor 1 c) (factor (-1) c))

/-- The two monic factors multiply to the original quartic after restoring its leading coefficient. -/
theorem quartic_factor_product {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c d e x r : 𝕜}
    (hd : d ≠ 0) (he : e ≠ 0) (ha : a*d^2 = b^2*e)
    (hr : r^2 = d^2 + 8*(b*d⁻¹)*e^2 + -4*c*e) :
    e * ((b*d⁻¹ + (d+1*r)*(2*e)⁻¹*x+x^2) * (b*d⁻¹ + (d+(-1)*r)*(2*e)⁻¹*x+x^2)) =
      a+b*x+c*x^2+d*x^3+e*x^4 := by
  have ak : a = e*(b*d⁻¹)^2 := by field_simp; linear_combination ha
  have bk : b = d*(b*d⁻¹) := by field_simp
  generalize b*d⁻¹ = k at *
  rw [ak, bk, show d + 1*r = d+r by ring, show d + (-1)*r = d-r by ring]
  field_simp
  linear_combination -x^2 * hr

end UnsplitQuartics
open UnsplitQuartics

/-- Preserve the power's branch by keeping the product of quadratic factors inside it. -/
def rubi01_03_02Rule002UnsplitQuadraticFactors : CalculusRule :=
  { rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients with
    id := "integration.rubi01_03_02Rule002UnsplitQuadraticFactors"
    conditions := [.eq (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))
        (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")),
      .ne (.var "d") (.int 0), .ne (.var "e") (.int 0),
      .defined (.app2 .root (.app2 .add
        (.app2 .add (.pow (.var "d") (.int 2))
          (.app2 .mul (.app2 .mul (.int 8) (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1))))) (.pow (.var "e") (.int 2))))
        (.app2 .mul (.app2 .mul (.int (-4)) (.var "c")) (.var "e"))) (.int 2))]
    result := .var "I1"
    integrals := [("I1", mul u (.pow (product (v "c")) (v "p")))] }

noncomputable def rubi01_03_02Rule002UnsplitQuadraticFactors.heads : List HeadSemantics := []

private theorem rubi01_03_02Rule002UnsplitQuadraticFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule002UnsplitQuadraticFactors.conditions rubi01_03_02Rule002UnsplitQuadraticFactors.body rubi01_03_02Rule002UnsplitQuadraticFactors.result rubi01_03_02Rule002UnsplitQuadraticFactors.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_03_02Rule002UnsplitQuadraticFactors, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingAnyCoefficients, DefinednessConditionsHold, assignmentWithIntegrals,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor, UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v] at hc hv hF ⊢
  read_rule at hc hv hF ⊢
  obtain ⟨ha, hd, he, -⟩ := hc
  have hr := L.root_sq _ hv.2
  have eq := quartic_factor_product (x := x) (c := env "c") hd he ha hr
  simp only [one_mul, zero_mul, add_zero] at eq ⊢
  rw [eq]
  have e2 := mul_ne_zero (show (2 : 𝕜) ≠ 0 by norm_num) he
  tauto

theorem rubi01_03_02Rule002UnsplitQuadraticFactors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule002UnsplitQuadraticFactors.heads rubi01_03_02Rule002UnsplitQuadraticFactors .real :=
  ⟨by simp [rubi01_03_02Rule002UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule002UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule002UnsplitQuadraticFactors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_03_02Rule002UnsplitQuadraticFactors.heads rubi01_03_02Rule002UnsplitQuadraticFactors .complex :=
  ⟨by simp [rubi01_03_02Rule002UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule002UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_03_02Rule002UnsplitQuadraticFactors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_03_02Rule002UnsplitQuadraticFactorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_03_02Rule002UnsplitQuadraticFactors.withConstantsOffCut with id := "integration.rubi01_03_02Rule002UnsplitQuadraticFactorsWithConstantsOffCut" }

/-- The heads of `rubi01_03_02Rule002UnsplitQuadraticFactorsWithConstantsOffCut`. -/
noncomputable def rubi01_03_02Rule002UnsplitQuadraticFactorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_03_02Rule002UnsplitQuadraticFactors.heads

theorem rubi01_03_02Rule002UnsplitQuadraticFactorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_03_02Rule002UnsplitQuadraticFactorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_03_02Rule002UnsplitQuadraticFactorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_03_02Rule002UnsplitQuadraticFactors.heads]) rubi01_03_02Rule002UnsplitQuadraticFactors_holds_off_all_cuts
/-- Preserve the power's branch by keeping the product of quadratic factors inside it. -/
def rubi01_03_02Rule003UnsplitQuadraticFactors : CalculusRule :=
  { rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients with
    id := "integration.rubi01_03_02Rule003UnsplitQuadraticFactors"
    conditions := [.eq (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))
        (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")),
      .ne (.var "d") (.int 0), .ne (.var "e") (.int 0),
      .defined (.app2 .root (.app2 .add
        (.app2 .add (.pow (.var "d") (.int 2))
          (.app2 .mul (.app2 .mul (.int 8) (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1))))) (.pow (.var "e") (.int 2))))
        (.app2 .mul (.app2 .mul (.int (-4)) (.int 0)) (.var "e"))) (.int 2))]
    result := .var "I1"
    integrals := [("I1", mul u (.pow (product (.int 0)) (v "p")))] }

noncomputable def rubi01_03_02Rule003UnsplitQuadraticFactors.heads : List HeadSemantics := []

private theorem rubi01_03_02Rule003UnsplitQuadraticFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule003UnsplitQuadraticFactors.conditions rubi01_03_02Rule003UnsplitQuadraticFactors.body rubi01_03_02Rule003UnsplitQuadraticFactors.result rubi01_03_02Rule003UnsplitQuadraticFactors.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_03_02Rule003UnsplitQuadraticFactors, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingAnyCoefficients, DefinednessConditionsHold, assignmentWithIntegrals,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor, UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v] at hc hv hF ⊢
  read_rule at hc hv hF ⊢
  obtain ⟨ha, hd, he, -⟩ := hc
  have hr := L.root_sq _ hv.2
  have eq := quartic_factor_product (x := x) (c := 0) hd he ha hr
  simp only [one_mul, zero_mul, add_zero] at eq ⊢
  rw [eq]
  have e2 := mul_ne_zero (show (2 : 𝕜) ≠ 0 by norm_num) he
  tauto

theorem rubi01_03_02Rule003UnsplitQuadraticFactors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule003UnsplitQuadraticFactors.heads rubi01_03_02Rule003UnsplitQuadraticFactors .real :=
  ⟨by simp [rubi01_03_02Rule003UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule003UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule003UnsplitQuadraticFactors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_03_02Rule003UnsplitQuadraticFactors.heads rubi01_03_02Rule003UnsplitQuadraticFactors .complex :=
  ⟨by simp [rubi01_03_02Rule003UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule003UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_03_02Rule003UnsplitQuadraticFactors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_03_02Rule003UnsplitQuadraticFactorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_03_02Rule003UnsplitQuadraticFactors.withConstantsOffCut with id := "integration.rubi01_03_02Rule003UnsplitQuadraticFactorsWithConstantsOffCut" }

/-- The heads of `rubi01_03_02Rule003UnsplitQuadraticFactorsWithConstantsOffCut`. -/
noncomputable def rubi01_03_02Rule003UnsplitQuadraticFactorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_03_02Rule003UnsplitQuadraticFactors.heads

theorem rubi01_03_02Rule003UnsplitQuadraticFactorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_03_02Rule003UnsplitQuadraticFactorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_03_02Rule003UnsplitQuadraticFactorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_03_02Rule003UnsplitQuadraticFactors.heads]) rubi01_03_02Rule003UnsplitQuadraticFactors_holds_off_all_cuts
/-- Preserve the power's branch by keeping the product of quadratic factors inside it. -/
def rubi01_03_02Rule006UnsplitQuadraticFactors : CalculusRule :=
  { rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients with
    id := "integration.rubi01_03_02Rule006UnsplitQuadraticFactors"
    conditions := [.eq (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))
        (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")),
      .ne (.var "d") (.int 0), .ne (.var "e") (.int 0),
      .defined (.app2 .root (.app2 .add
        (.app2 .add (.pow (.var "d") (.int 2))
          (.app2 .mul (.app2 .mul (.int 8) (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1))))) (.pow (.var "e") (.int 2))))
        (.app2 .mul (.app2 .mul (.int (-4)) (.var "c")) (.var "e"))) (.int 2))]
    result := .var "I1"
    integrals := [("I1", mul (mul monomial u) (.pow (product (v "c")) (v "p")))] }

noncomputable def rubi01_03_02Rule006UnsplitQuadraticFactors.heads : List HeadSemantics := []

private theorem rubi01_03_02Rule006UnsplitQuadraticFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule006UnsplitQuadraticFactors.conditions rubi01_03_02Rule006UnsplitQuadraticFactors.body rubi01_03_02Rule006UnsplitQuadraticFactors.result rubi01_03_02Rule006UnsplitQuadraticFactors.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_03_02Rule006UnsplitQuadraticFactors, rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients, DefinednessConditionsHold, assignmentWithIntegrals,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor, UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v] at hc hv hF ⊢
  read_rule at hc hv hF ⊢
  obtain ⟨ha, hd, he, -⟩ := hc
  have hr := L.root_sq _ hv.2
  have eq := quartic_factor_product (x := x) (c := env "c") hd he ha hr
  simp only [one_mul, zero_mul, add_zero] at eq ⊢
  rw [eq]
  have e2 := mul_ne_zero (show (2 : 𝕜) ≠ 0 by norm_num) he
  tauto

theorem rubi01_03_02Rule006UnsplitQuadraticFactors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule006UnsplitQuadraticFactors.heads rubi01_03_02Rule006UnsplitQuadraticFactors .real :=
  ⟨by simp [rubi01_03_02Rule006UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule006UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule006UnsplitQuadraticFactors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_03_02Rule006UnsplitQuadraticFactors.heads rubi01_03_02Rule006UnsplitQuadraticFactors .complex :=
  ⟨by simp [rubi01_03_02Rule006UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule006UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_03_02Rule006UnsplitQuadraticFactors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_03_02Rule006UnsplitQuadraticFactorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_03_02Rule006UnsplitQuadraticFactors.withConstantsOffCut with id := "integration.rubi01_03_02Rule006UnsplitQuadraticFactorsWithConstantsOffCut" }

/-- The heads of `rubi01_03_02Rule006UnsplitQuadraticFactorsWithConstantsOffCut`. -/
noncomputable def rubi01_03_02Rule006UnsplitQuadraticFactorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_03_02Rule006UnsplitQuadraticFactors.heads

theorem rubi01_03_02Rule006UnsplitQuadraticFactorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_03_02Rule006UnsplitQuadraticFactorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_03_02Rule006UnsplitQuadraticFactorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_03_02Rule006UnsplitQuadraticFactors.heads]) rubi01_03_02Rule006UnsplitQuadraticFactors_holds_off_all_cuts
/-- Preserve the power's branch by keeping the product of quadratic factors inside it. -/
def rubi01_03_02Rule007UnsplitQuadraticFactors : CalculusRule :=
  { rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients with
    id := "integration.rubi01_03_02Rule007UnsplitQuadraticFactors"
    conditions := [.eq (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))
        (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")),
      .ne (.var "d") (.int 0), .ne (.var "e") (.int 0),
      .defined (.app2 .root (.app2 .add
        (.app2 .add (.pow (.var "d") (.int 2))
          (.app2 .mul (.app2 .mul (.int 8) (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1))))) (.pow (.var "e") (.int 2))))
        (.app2 .mul (.app2 .mul (.int (-4)) (.int 0)) (.var "e"))) (.int 2))]
    result := .var "I1"
    integrals := [("I1", mul (mul monomial u) (.pow (product (.int 0)) (v "p")))] }

noncomputable def rubi01_03_02Rule007UnsplitQuadraticFactors.heads : List HeadSemantics := []

private theorem rubi01_03_02Rule007UnsplitQuadraticFactors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule007UnsplitQuadraticFactors.conditions rubi01_03_02Rule007UnsplitQuadraticFactors.body rubi01_03_02Rule007UnsplitQuadraticFactors.result rubi01_03_02Rule007UnsplitQuadraticFactors.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_03_02Rule007UnsplitQuadraticFactors, rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingAnyCoefficients, DefinednessConditionsHold, assignmentWithIntegrals,
    UnsplitQuartics.u, UnsplitQuartics.monomial, UnsplitQuartics.product, UnsplitQuartics.factor, UnsplitQuartics.root, UnsplitQuartics.disc, UnsplitQuartics.offset, UnsplitQuartics.sq, UnsplitQuartics.inv, UnsplitQuartics.add, UnsplitQuartics.mul, UnsplitQuartics.v] at hc hv hF ⊢
  read_rule at hc hv hF ⊢
  obtain ⟨ha, hd, he, -⟩ := hc
  have hr := L.root_sq _ hv.2
  have eq := quartic_factor_product (x := x) (c := 0) hd he ha hr
  simp only [one_mul, zero_mul, add_zero] at eq ⊢
  rw [eq]
  have e2 := mul_ne_zero (show (2 : 𝕜) ≠ 0 by norm_num) he
  tauto

theorem rubi01_03_02Rule007UnsplitQuadraticFactors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule007UnsplitQuadraticFactors.heads rubi01_03_02Rule007UnsplitQuadraticFactors .real :=
  ⟨by simp [rubi01_03_02Rule007UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule007UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule007UnsplitQuadraticFactors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_03_02Rule007UnsplitQuadraticFactors.heads rubi01_03_02Rule007UnsplitQuadraticFactors .complex :=
  ⟨by simp [rubi01_03_02Rule007UnsplitQuadraticFactors.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_03_02Rule007UnsplitQuadraticFactors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_03_02Rule007UnsplitQuadraticFactors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_03_02Rule007UnsplitQuadraticFactorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_03_02Rule007UnsplitQuadraticFactors.withConstantsOffCut with id := "integration.rubi01_03_02Rule007UnsplitQuadraticFactorsWithConstantsOffCut" }

/-- The heads of `rubi01_03_02Rule007UnsplitQuadraticFactorsWithConstantsOffCut`. -/
noncomputable def rubi01_03_02Rule007UnsplitQuadraticFactorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_03_02Rule007UnsplitQuadraticFactors.heads

theorem rubi01_03_02Rule007UnsplitQuadraticFactorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_03_02Rule007UnsplitQuadraticFactorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_03_02Rule007UnsplitQuadraticFactorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_03_02Rule007UnsplitQuadraticFactors.heads]) rubi01_03_02Rule007UnsplitQuadraticFactors_holds_off_all_cuts

end OSR.Rubi
