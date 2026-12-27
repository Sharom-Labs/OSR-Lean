module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules093To104WithPowersOfLinearInArccotOrArctan
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Inverse-tangent recurrences over x² times a square root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation : CalculusRule := { rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:89"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))] }

def rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads : List HeadSemantics := []

theorem rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.conditions
      rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.body rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.result
      rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation, rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have he1 := hcs
  subst he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hba.mono fun x h => Or.inl (atc.ne _ h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd : d ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hbdb0
    rw [hbc2]
    simp [h]
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬x = 0 ∨ P.powDefined (d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbai hd1 h1 hp1
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan (c * t) = z2 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z2 = z2 at *
  have hbda_t : t ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz2
  grind

theorem rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads], fun E _ =>
    rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation : CalculusRule := { rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:98"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))] }

def rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads : List HeadSemantics := []

theorem rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.conditions
      rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.body rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.result
      rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation, rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  have he1 := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨hbea0, hbeb0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd : d ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hbeb0
    rw [hbd2]
    simp [h]
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬x = 0 ∨ P.powDefined (d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbbi hd1 h1 hp1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z2 = z5 at *
  have hbea_t : t ≠ 0 := by
    rintro rfl
    simp at hbea0
  field_simp
  subst hz5
  grind

theorem rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads], fun E _ =>
    rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithQuadraticRelation_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
