module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules056To067OfSinCosSinhOrCoshTimesErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section


/-! # Trigonometric and hyperbolic products with error functions without rule-selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed expansion for RUBI 8.1 #56, without rule-selection tests. -/
def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection : CalculusRule := { rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion with
  id := "integration.rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:56"
  conditions := [] }

noncomputable def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads

theorem rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.conditions rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.body rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.result rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hi, hid,
    two_ne_zero, K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

theorem rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads, Heads.imaginaryUnit, Heads.erf], fun E hE => rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads]) hE).2 complex_sin_exp⟩

/-- The printed expansion for RUBI 8.1 #57, without rule-selection tests. -/
def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection : CalculusRule := { rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion with
  id := "integration.rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:57"
  conditions := [] }

noncomputable def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads

theorem rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.conditions rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.body rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.result rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, hi, hid,
    two_ne_zero, K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

theorem rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads, Heads.imaginaryUnit, Heads.erfc], fun E hE => rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads]) hE).2 complex_sin_exp⟩

/-- The printed expansion for RUBI 8.1 #58, without rule-selection tests. -/
def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection : CalculusRule := { rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion with
  id := "integration.rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:58"
  conditions := [] }

noncomputable def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads

theorem rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hsin : ∀ u, I.sin u = ι * 2⁻¹ * (I.exp (-(ι * u)) - I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.conditions rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.body rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.result rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, hi, hid,
    two_ne_zero, K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [hsin, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

theorem rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads, Heads.imaginaryUnit, Heads.erfi], fun E hE => rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads]) hE).2 complex_sin_exp⟩

/-- The printed expansion for RUBI 8.1 #59, without rule-selection tests. -/
def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection : CalculusRule := { rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion with
  id := "integration.rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:59"
  conditions := [] }

noncomputable def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads

theorem rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.conditions rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.body rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.result rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hi, hid,
    two_ne_zero, K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

theorem rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads, Heads.imaginaryUnit, Heads.erf], fun E hE => rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads]) hE).2 complex_cos_exp⟩

/-- The printed expansion for RUBI 8.1 #60, without rule-selection tests. -/
def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection : CalculusRule := { rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion with
  id := "integration.rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:60"
  conditions := [] }

noncomputable def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads

theorem rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.conditions rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.body rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.result rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom, hi, hid,
    two_ne_zero, K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

theorem rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads, Heads.imaginaryUnit, Heads.erfc], fun E hE => rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads]) hE).2 complex_cos_exp⟩

/-- The printed expansion for RUBI 8.1 #61, without rule-selection tests. -/
def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection : CalculusRule := { rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion with
  id := "integration.rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:61"
  conditions := [] }

noncomputable def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads

theorem rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) {ι : 𝕜}
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcos : ∀ u, I.cos u = 2⁻¹ * (I.exp (-(ι * u)) + I.exp (ι * u))) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.conditions rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.body rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.result rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom, hi, hid,
    two_ne_zero, K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [hcos, show -(ι * (c + d * t ^ 2)) = -(ι * c) + -(ι * d * t ^ 2) by ring,
    show ι * (c + d * t ^ 2) = ι * c + ι * d * t ^ 2 by ring]
  ring

theorem rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads, Heads.imaginaryUnit, Heads.erfi], fun E hE => rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads]) hE) (imaginaryUnit_complex (by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads]) hE).1 (imaginaryUnit_complex (by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads]) hE).2 complex_cos_exp⟩

/-- The printed expansion for RUBI 8.1 #62, without rule-selection tests. -/
def rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection : CalculusRule := { rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion with
  id := "integration.rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:62"
  conditions := [] }

noncomputable def rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads

theorem rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.conditions rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.body rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.result rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
    two_ne_zero, K.pow_neg_one, K.pow_two, C.exp_ne]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

theorem rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

theorem rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

/-- The printed expansion for RUBI 8.1 #63, without rule-selection tests. -/
def rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection : CalculusRule := { rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion with
  id := "integration.rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:63"
  conditions := [] }

noncomputable def rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads

theorem rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.conditions rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.body rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.result rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
    two_ne_zero, K.pow_neg_one, K.pow_two, C.exp_ne]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

theorem rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

theorem rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

/-- The printed expansion for RUBI 8.1 #64, without rule-selection tests. -/
def rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection : CalculusRule := { rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion with
  id := "integration.rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:64"
  conditions := [] }

noncomputable def rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads

theorem rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.conditions rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.body rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.result rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom,
    two_ne_zero, K.pow_neg_one, K.pow_two, C.exp_ne]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [C.sinh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

theorem rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

theorem rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

/-- The printed expansion for RUBI 8.1 #65, without rule-selection tests. -/
def rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection : CalculusRule := { rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion with
  id := "integration.rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:65"
  conditions := [] }

noncomputable def rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads

theorem rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.conditions rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.body rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.result rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
    two_ne_zero, K.pow_neg_one, K.pow_two, C.exp_ne]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

theorem rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

theorem rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads, Heads.erf], fun E hE => rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansionWithoutSelection.heads, rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads]) hE)⟩

/-- The printed expansion for RUBI 8.1 #66, without rule-selection tests. -/
def rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection : CalculusRule := { rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion with
  id := "integration.rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:66"
  conditions := [] }

noncomputable def rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads

theorem rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.conditions rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.body rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.result rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
    two_ne_zero, K.pow_neg_one, K.pow_two, C.exp_ne]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

theorem rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

theorem rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erfc], fun E hE => rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads]) hE)⟩

/-- The printed expansion for RUBI 8.1 #67, without rule-selection tests. -/
def rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection : CalculusRule := { rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion with
  id := "integration.rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:67"
  conditions := [] }

noncomputable def rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads

theorem rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.conditions rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.body rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.result rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom,
    two_ne_zero, K.pow_neg_one, K.pow_two, C.exp_ne]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [C.cosh_exp, ← C.exp_neg, show -(c + d * t ^ 2) = -c + -(d * t ^ 2) by ring]
  ring

theorem rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

theorem rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads, Heads.erfi], fun E hE => rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansionWithoutSelection.heads, rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads]) hE)⟩

end OSR.Rubi
