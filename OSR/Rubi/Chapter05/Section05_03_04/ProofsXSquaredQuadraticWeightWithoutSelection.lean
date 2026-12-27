module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules071To072OfXSquaredAndQuadraticBinomialPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Inverse tangent with an extra x² in the quadratic weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate with
  id := "integration.rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:63"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.conditions
      rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.body rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.result
      rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions, rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hc, hq⟩ := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hq2 : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:72"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.result
      rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hq⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hq2 : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hc : c ≠ 0 := hbba0
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
