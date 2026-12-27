module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsPalindromicQuarticSamples
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # The complex logarithm variants of §1.3.2 #17–18 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

local notation "𝕀" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.complexWithHeads E

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm : CalculusRule :=
  palindromicComplexVariant true false (palindromicChartSign false) "ComplexLogarithm"

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.HoldsOffAllCutsWithHeads
      rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.heads .complex :=
  pal_complex_holds true false _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E true false false _

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm : CalculusRule :=
  palindromicComplexVariant true false (palindromicChartSign true) "NegativeComplexLogarithm"

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.HoldsOffAllCutsWithHeads
      rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  pal_complex_holds true false _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E true false true _

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm : CalculusRule :=
  palindromicComplexVariant true true (palindromicChartSign false) "ComplexSquareLogarithm"

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm_holds_complex :
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  pal_complex_holds true true _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E true true false _

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm : CalculusRule :=
  palindromicComplexVariant true true (palindromicChartSign true) "NegativeComplexSquareLogarithm"

def rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm_holds_complex :
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  pal_complex_holds true true _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E true true true _

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm : CalculusRule :=
  palindromicComplexVariant false false (palindromicChartSign false) "ComplexLogarithm"

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.HoldsOffAllCutsWithHeads
      rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm.heads .complex :=
  pal_complex_holds false false _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E false false false _

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm : CalculusRule :=
  palindromicComplexVariant false false (palindromicChartSign true) "NegativeComplexLogarithm"

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_holds_off_all_cuts :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.HoldsOffAllCutsWithHeads
      rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm.heads .complex :=
  pal_complex_holds false false _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E false false true _

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm : CalculusRule :=
  palindromicComplexVariant false true (palindromicChartSign false) "ComplexSquareLogarithm"

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm_holds_complex :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  pal_complex_holds false true _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormComplexSquareLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E false true false _

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm : CalculusRule :=
  palindromicComplexVariant false true (palindromicChartSign true) "NegativeComplexSquareLogarithm"

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm_holds_complex :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  pal_complex_holds false true _ _ (by norm_num [palindromicChartSign])

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormNegativeComplexSquareLogarithm
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  pal_complex_applies E false true true _

end OSR.Rubi
