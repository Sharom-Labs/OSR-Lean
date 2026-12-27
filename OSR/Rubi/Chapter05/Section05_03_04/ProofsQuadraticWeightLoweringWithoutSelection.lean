module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsQuadraticRecurrencesWithDenominatorConditions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Lowering the quadratic exponent in inverse-tangent recurrences -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditionsOffArctanCut : CalculusRule := { rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditions with
  id := "integration.rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditionsOffArctanCut"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:9"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)] }

def rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditionsOffArctanCut.heads : List HeadSemantics := []

theorem rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditionsOffArctanCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditionsOffArctanCut.heads rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditionsOffArctanCut .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditionsOffArctanCut.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:14"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "q") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0)] }

def rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.result
      rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hg2, hg3⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditionsOffArctanCut : CalculusRule := { rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditions with
  id := "integration.rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditionsOffArctanCut"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:11"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)] }

def rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditionsOffArctanCut.heads : List HeadSemantics := []

theorem rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditionsOffArctanCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditionsOffArctanCut.heads rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditionsOffArctanCut .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditionsOffArctanCut.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:16"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "q") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0)] }

def rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.result
      rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hg2, hg3⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _)).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W3 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W4 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W5 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
