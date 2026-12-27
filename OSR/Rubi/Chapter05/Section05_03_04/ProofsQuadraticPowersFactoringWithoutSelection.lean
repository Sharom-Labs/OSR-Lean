module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Factoring a quadratic out of a power with arbitrary inverse-tangent weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation : CalculusRule := { rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion with
  id := "integration.rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:79"
  offCutComplex := []
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))] }

def rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.heads : List HeadSemantics := []

theorem rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.conditions
      rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.body rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.result rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation, rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "q" = q, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f at *
  subst e
  have hm : P.powDefined (f * x) m := by tauto
  have hq : P.powDefined (d + c ^ 2 * d * x ^ 2) q := by tauto
  have hX := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2)
    1 2 hm rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hQ := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + -1 * 1)
    (r := P.pow (d + c ^ 2 * d * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)⁻¹)
    1 (-1) hq rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  have h0 := L.pow.ne_zero _ _ hq
  refine ⟨by tauto, pow_ne_zero 2 hf, ?_⟩
  simp only [hX.2, hQ.2]
  generalize hQvalue : d + c ^ 2 * d * x ^ 2 = Q at h0 ⊢
  field_simp
  rw [← hQvalue]
  ring

theorem rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.heads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.heads], fun E _ =>
    rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.heads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation.heads], fun E _ =>
    rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansionWithQuadraticRelation_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation : CalculusRule := { rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion with
  id := "integration.rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:80"
  offCutComplex := []
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))] }

def rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.heads : List HeadSemantics := []

theorem rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.conditions
      rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.body rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.result rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation, rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "q" = q, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f at *
  subst e
  have hm : P.powDefined (f * x) m := by tauto
  have hq : P.powDefined (d + c ^ 2 * d * x ^ 2) q := by tauto
  have hX := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2)
    1 2 hm rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hQ := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + -1 * 1)
    (r := P.pow (d + c ^ 2 * d * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)⁻¹)
    1 (-1) hq rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  have h0 := L.pow.ne_zero _ _ hq
  refine ⟨by tauto, pow_ne_zero 2 hf, ?_⟩
  simp only [hX.2, hQ.2]
  generalize hQvalue : d + c ^ 2 * d * x ^ 2 = Q at h0 ⊢
  field_simp
  rw [← hQvalue]
  ring

theorem rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.heads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.heads], fun E _ =>
    rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.heads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation.heads], fun E _ =>
    rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansionWithQuadraticRelation_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
