module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules003To028
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalRootBase
import OSR.Toolkit.ReciprocalRootPolynomial

/-!
# Substitutions `y = 1/(c x)^(1/k)` with the scale inside the power

Rubi 4.17.3.0 1.1.3.8 #22 substitutes `y = 1/(c x)^(1/k)`, where `k` is the denominator of `m`, and takes `c` out of the powers of `x`, `x^n = c^(-n) y^(-k n)`, for an integer `n` or `c > 0`.
The variant `ScaleInsidePower` keeps `x^n = (1/(c y^k))^n`, and then nothing is asked of `n` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- `(1/(c y^k))^n` in place of `c^(-n) y^(-k n)` in the new integral: no condition on `n`, nor on the sign of `c`. -/
def rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitution with
  id := rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitution.id ++ "ScaleInsidePower"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.fn "Pq" (.args [(.app2 .mul (.pow (.var "c") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])))))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n")))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int 1))) (.int 1))) (.int (-1)))))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []), .rat (.var "m"), .ne (.var "c") (.int 0), .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "Rubi 4.17.3.0 1.1.3.8 #22, with the scale c inside the power, for every n" }

/-- The heads `rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialDegree, OSR.Heads.denominator]

theorem rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (D : DenominatorHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.x rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.conditions rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.body rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.result rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.integrals rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  exact EqualValuesUpToFactor.insert_factor_before_weight (EqualValuesUpToFactor.reciprocal_root_polynomial O.pow hP hX (hc _ (List.mem_of_getElem? (i := 0) rfl))
    (hc _ (List.mem_of_getElem? (i := 3) rfl)) r h0)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))

theorem rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads, Heads.denominator, Heads.isPolynomial, Heads.polynomialDegree], fun E hE => rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl)
    (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads, Heads.denominator, Heads.isPolynomial, Heads.polynomialDegree], fun E hE => rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl)
    (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl)⟩

end OSR.Rubi
