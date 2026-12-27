module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReduction
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules030To032WithPowersOfLinearInArccotAndQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules065To067WithPowersOfXAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Inverse-tangent recurrences differentiated against a quadratic weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyNondegenerate with
  id := "integration.rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:23"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.conditions
      rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.body rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.result
      rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions, rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, hn2, hn4⟩ := hcs
  subst he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hba.mono fun x h => Or.inl (atc.ne _ h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : d ≠ 0 := by
    intro hd
    apply hbc0
    simp [hd]
  have hdSquared : d ^ 2 ≠ 0 := pow_ne_zero 2 hg1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (c ^ 2 * d) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbc1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.arctan (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.arctan (c * t)) (p + 1) = P.pow (a + b * I.arctan (c * t)) p *
    (a + b * I.arctan (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W3 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate with
  id := "integration.rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:24"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.body rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.result
      rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions, rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn4⟩ := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hn2 : c ≠ 0 := hbaa0
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : d ≠ 0 := by
    intro hd
    apply hbd0
    simp [hd]
  have hdSquared : d ^ 2 ≠ 0 := pow_ne_zero 2 hg1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (c ^ 2 * d) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add (((K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = P.pow (a + b * I.arctan ((c * t)⁻¹)) p
    * (a + b * I.arctan ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate with
  id := "integration.rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:59"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.conditions
      rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.body rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.result
      rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions, rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hg2, hn2⟩ := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hg1 := mul_ne_zero (pow_ne_zero 2 hg2) hd
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate with
  id := "integration.rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:60"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.result
      rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn2⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg2 : c ≠ 0 := hbba0
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hg1 := mul_ne_zero (pow_ne_zero 2 hg2) hd
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
