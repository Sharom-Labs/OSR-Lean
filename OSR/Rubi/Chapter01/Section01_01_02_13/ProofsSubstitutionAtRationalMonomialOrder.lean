module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_13.StatedRule005
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rational-order substitution with transported affine and quadratic factors -/

namespace OSR.Rubi

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- Only the denominator of the rational monomial order and the written scale are needed. -/
def rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder : CalculusRule := { rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution with
  id := "integration.rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p:5"
  conditions := [.rat (.var "m"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.x
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.conditions
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.body
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.result
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.integrals
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.mul_left (.fn _ (.cons (.variable_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) .nil)) (.root_pow K r)) (.pow
    (.linear_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 1) rfl))))) (.var rfl) (by decide))

theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.heads
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.heads, Heads.denominator],
    fun E hE =>
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.heads
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.heads, Heads.denominator],
    fun E hE =>
      rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k =>
      if k = "m" ∨ k = "b" ∨ k = "d" ∨ k = "n" ∨ k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.body := by
  norm_num [rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder, rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨0, by norm_num⟩

theorem rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k =>
      if k = "m" ∨ k = "b" ∨ k = "d" ∨ k = "n" ∨ k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder.body := by
  norm_num [rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtRationalOrder, rubi01_01_02_13Rule005PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨0, by norm_num⟩

end

end OSR.Rubi
