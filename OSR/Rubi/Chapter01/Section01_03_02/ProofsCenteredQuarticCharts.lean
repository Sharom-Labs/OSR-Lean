module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsCenteredQuarticComplex

@[expose] public section
noncomputable section

/-! # The complex chart variants of §1.3.2 #10–13 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

def rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart true true 1 "ComplexLogarithm"

def rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm.heads .complex :=
  centered_complex_holds true true 1 _ (by norm_num)

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule010QuadraticOverQuarticClosedFormComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E true true 1 (.inl rfl)

def rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart true true (-1) "NegativeComplexLogarithm"

def rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  centered_complex_holds true true (-1) _ (by norm_num)

theorem rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule010QuadraticOverQuarticClosedFormNegativeComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E true true (-1) (.inr rfl)

def rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart false true 1 "ComplexLogarithm"

def rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm.heads .complex :=
  centered_complex_holds false true 1 _ (by norm_num)

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E false true 1 (.inl rfl)

def rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart false true (-1) "NegativeComplexLogarithm"

def rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  centered_complex_holds false true (-1) _ (by norm_num)

theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E false true (-1) (.inr rfl)

def rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart true false 1 "ComplexLogarithm"

def rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm.heads .complex :=
  centered_complex_holds true false 1 _ (by norm_num)

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule012QuadraticOverQuarticClosedFormComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E true false 1 (.inl rfl)

def rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart true false (-1) "NegativeComplexLogarithm"

def rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  centered_complex_holds true false (-1) _ (by norm_num)

theorem rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule012QuadraticOverQuarticClosedFormNegativeComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E true false (-1) (.inr rfl)

def rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart false false 1 "ComplexLogarithm"

def rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm.heads .complex :=
  centered_complex_holds false false 1 _ (by norm_num)

theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E false false 1 (.inl rfl)

def rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm : CalculusRule :=
  centeredQuarticComplexChart false false (-1) "NegativeComplexLogarithm"

def rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.HoldsOffAllCutsWithHeads rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  centered_complex_holds false false (-1) _ (by norm_num)

theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedFormNegativeComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  centered_complex_applies E false false (-1) (.inr rfl)

end OSR.Rubi
