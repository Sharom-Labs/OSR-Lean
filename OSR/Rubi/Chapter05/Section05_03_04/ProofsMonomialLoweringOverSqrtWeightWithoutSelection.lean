module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules088To089OfXPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Lowering a monomial power over a quadratic square root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate with
  id := "integration.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:81"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)] }

def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I):
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.conditions
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.body rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.result
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hc, hm⟩ := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro h
    exact hbeu0 (by simp [h])
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan (c * t) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:90"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "m") (.int 0)] }

def rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I):
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.result
      rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hm⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro h
    exact hbfu0 (by simp [h])
  have hc : c ≠ 0 := hbba0
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbe.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbci hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:89"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)] }

def rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : InverseFunctionDerivativeLaws I) (h2 : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.result
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.integrals := fun env h t hF => by
  have H := rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws I P K h1 h2 env h t hF
  refine ⟨H.1, fun Φ hΦ => ?_⟩
  obtain ⟨d1, d2⟩ := H.2 Φ hΦ
  refine ⟨d1.mono fun v hv => ?_, d2.congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, DefinedWithPowers, true_and, and_assoc] at hv ⊢
    exact hv
  · simp only [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, evalWithPowers]
    ring

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
